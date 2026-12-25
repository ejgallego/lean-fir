import Batteries.Tactic.OpenPrivate
import FirTalos.HostedGeneralSimulation
import FirTalos.HostedInitialStore
import FirTalos.HostedExternalAdvance
import FirTalos.HostedPanicAdvance
import Fir.Wasm.Concrete.SpecHeapRead

/-!
# Reached external calls in the general simulation

For a compiled ordinary call, relate the reached source request to its
runtime import, including refusal, panic, exhaustion and successful calls
whose result cannot be bound. Successful imports preserve the cache image
and the address map for all live caller values. Exhaustion uses the
oracle's resource evidence at the exact target invocation.

The Tier 1 checker rules out calls to panicCore. It also gives ownership
and closed argument graphs at every ordinary call. The separate condition
on fields elsewhere in the live heap remains necessary for the live-map
host interface. See FIR-BUG-contract-open-field-at-external-call.
-/

set_option autoImplicit false

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
  Fir.Compiler.Primitives
open scoped Fir.LeanIR.Spec.RC
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

open private split_program from FirTalos.HostedContinuation
open private bind_success from FirTalos.HostedEntry
open private validator_bind_ok validateImportPrefix_ok_of_validateModule
  validateImportPrefix_runtime_decompose from FirTalos.HostedReadResolver
open private resultLane from FirTalos.HostedOracleRelated
open private PersistentPreserved persistentPreserved_refl persistentPreserved_trans
  persistentPreserved_retains persistentPreserved_release
  NoFail noFail_pure noFail_bind noFail_need noFail_ensure noFail_live
  noFail_checkedValue noFail_scopeArg noFail_arrayMapM noFail_releaseAt
  from FirTalos.HostedBalancedRC
open private check_let_tail_dc' from FirTalos.HostedDirectCallContract
open private readDeclaredCaches readDeclaredCachesFrom from FirTalos.HostedCacheState
open private bind_eq bindList from Fir.LeanIR.Spec.OwnershipParams
open private execOne_hostedAtomic_preserves_host from FirTalos.HostedTrace
open private binderNamesUnique_let_step progress_of_runCode_or_fault
  from FirTalos.HostedGeneralSimulation
open private hostedCompile_lower_and_route from FirTalos.HostedBackend
open private routeOne singletonResult? from Fir.Wasm.Emit.CachedExport
open private validateModuleShapeWithIndex firstDuplicateIndexed?
  firstDuplicateIndexed?_none_nodup insertDeclarationCall shape_throw
  declarationNames_nodup from Fir.Wasm.Validate
open private lane_eq concrete_roundtrip from FirTalos.HostedExternalAdvance
open private externalImport_execOne_error_exact from FirTalos.HostedExternalReplies

/-! ## Store & Runtime Invariants (`externals`, `readInstance`, `heapBytes`, `PersistentPreserved`, `hiddenWorld`) -/

private def HostPreservesExternals (hf : Wasm.HostFn Host) : Prop :=
  ∀ {before : Wasm.Store Host} {args vals : List Wasm.Value} {after : Wasm.Store Host},
    hf.invoke before args = .Return vals after → after.host.externals = before.host.externals

private theorem hostFn?_preserves_externals {op : RuntimeOp} {hf : Wasm.HostFn Host}
    (hSel : FirTalos.Concrete.hostFn? op = some hf) : HostPreservesExternals hf := by
  have hClear : ∀ s : Wasm.Store Host, (clearFailure s).host.externals = s.host.externals :=
    fun _ => rfl
  have hRepHeap : ∀ (s : Wasm.Store Host) m,
      (replaceHeap s m).host.externals = s.host.externals := fun _ _ => rfl
  have hRepRt : ∀ (s : Wasm.Store Host) r,
      (replaceRuntime s r).host.externals = s.host.externals := fun _ _ => rfl
  cases op with
  | literal value _ =>
      cases value with
      | nat v =>
          cases hSel
          intro before args vals after hRet
          unfold naturalLiteralFn naturalLiteralStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          exact hRepHeap _ _
      | str s =>
          cases hSel
          intro before args vals after hRet
          unfold stringLiteralFn stringLiteralStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          exact hRepHeap _ _
      | _ => simp [FirTalos.Concrete.hostFn?] at hSel
  | allocCtor info fields result =>
      cases hSel
      intro before args vals after hRet
      unfold allocCtorFn allocCtorStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hRepHeap _ _
  | objectProj index _ =>
      cases hSel
      intro before args vals after hRet
      unfold objectProjFn objectProjStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hClear _
  | usizeProj index =>
      cases hSel
      intro before args vals after hRet
      unfold usizeProjFn usizeProjStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hClear _
  | scalarProj width offset kind =>
      simp only [FirTalos.Concrete.hostFn?] at hSel
      split at hSel
      · cases hSel
        intro before args vals after hRet
        unfold scalarProjFn scalarProjStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        all_goals exact hClear _
      · cases hSel
  | cacheSet declaration kind =>
      simp only [FirTalos.Concrete.hostFn?] at hSel
      split at hSel
      · cases hSel
        intro before args vals after hRet
        unfold cacheSetFn cacheSetStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hRepRt _ _
      · cases hSel
  | partialApply function arity fixed fields result =>
      simp only [FirTalos.Concrete.hostFn?] at hSel
      split at hSel
      · cases hSel
        intro before args vals after hRet
        unfold partialApplyFn partialApplyStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hRepHeap _ _
      · cases hSel
  | closureApply _ _ => simp [FirTalos.Concrete.hostFn?] at hSel
  | closureMatches function arity fixed =>
      cases hSel
      intro before args vals after hRet
      unfold closureMatchesFn closureMatchesStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      · exact hClear _
      · rfl
  | closureProj function arity fixed index result =>
      simp only [FirTalos.Concrete.hostFn?] at hSel
      split at hSel
      · cases hSel
        intro before args vals after hRet
        unfold closureProjFn closureProjStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        exact hClear _
      · cases hSel
  | reset count =>
      cases hSel
      intro before args vals after hRet
      unfold resetFn resetStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hRepHeap _ _
  | reuse info updateHeader fields result =>
      cases hSel
      intro before args vals after hRet
      unfold reuseFn reuseStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hRepHeap _ _
  | box scalar result =>
      simp only [FirTalos.Concrete.hostFn?, Option.map_eq_some_iff] at hSel
      obtain ⟨k, _, rfl⟩ := hSel
      intro before args vals after hRet
      unfold boxFn boxStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hRepHeap _ _
  | unbox scalar =>
      simp only [FirTalos.Concrete.hostFn?, Option.map_eq_some_iff] at hSel
      obtain ⟨k, _, rfl⟩ := hSel
      intro before args vals after hRet
      unfold unboxFn unboxStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hClear _
  | isShared =>
      cases hSel
      intro before args vals after hRet
      unfold isSharedFn isSharedStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hClear _
  | objectSet index field =>
      cases hSel
      intro before args vals after hRet
      unfold objectSetFn objectSetStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hRepHeap _ _
  | usizeSet index =>
      cases hSel
      intro before args vals after hRet
      unfold usizeSetFn usizeSetStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hRepHeap _ _
  | scalarSet width offset kind =>
      simp only [FirTalos.Concrete.hostFn?] at hSel
      split at hSel
      · cases hSel
        intro before args vals after hRet
        unfold scalarSetFn scalarSetStep at hRet; dsimp only at hRet
        repeat' split at hRet
        all_goals cases hRet
        all_goals exact hRepHeap _ _
      · cases hSel
  | setTag tag =>
      cases hSel
      intro before args vals after hRet
      unfold setTagFn setTagStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hRepHeap _ _
  | inc amount check =>
      cases hSel
      intro before args vals after hRet
      unfold incrementFn incrementStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hRepHeap _ _
  | dec amount check objectFields? =>
      cases hSel
      intro before args vals after hRet
      unfold decrementFn decrementStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hRepHeap _ _
  | delete =>
      cases hSel
      intro before args vals after hRet
      unfold deleteFn deleteStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hRepHeap _ _
  | getTag =>
      cases hSel
      intro before args vals after hRet
      unfold getTagFn getTagStep at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals cases hRet
      exact hClear _

private theorem allocStep_preserves_externals
    {op : MemoryState → Except ConcreteError (MemoryState × Word32)}
    {before : Wasm.Store Host} {vals : List Wasm.Value} {after : Wasm.Store Host}
    (hRet : allocStep op before = .Return vals after) :
    after.host.externals = before.host.externals := by
  unfold allocStep at hRet
  cases hA : allocateIn op before.host.runtime.heap.released before.host.runtime.heap with
  | error e => rw [hA] at hRet; cases hRet
  | ok r =>
      rcases r with ⟨h, bs, w⟩
      rw [hA] at hRet; cases hRet; rfl

private theorem releaseStep_preserves_externals
    {op : MemoryState × ReleasedBlockIndex → Except ConcreteError (MemoryState × ReleasedBlockIndex)}
    {before : Wasm.Store Host} {vals : List Wasm.Value} {after : Wasm.Store Host}
    (hRet : releaseStep op before = .Return vals after) :
    after.host.externals = before.host.externals := by
  unfold releaseStep at hRet
  cases hR : op (before.host.runtime.heap, before.host.runtime.heap.released) with
  | error e => rw [hR] at hRet; cases hRet
  | ok r =>
      rcases r with ⟨h, bs⟩
      rw [hR] at hRet; cases hRet; rfl

private theorem reuseStep?_preserves_externals {op : RuntimeOp}
    {invokeFn : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (hReuse : FirTalos.Concrete.reuseStep? op = some invokeFn)
    {before : Wasm.Store Host} {args vals : List Wasm.Value} {after : Wasm.Store Host}
    (hRet : invokeFn before args = .Return vals after) :
    after.host.externals = before.host.externals := by
  cases op with
  | literal value _ =>
      cases value with
      | nat v =>
          cases hReuse
          unfold naturalLiteralReuse at hRet; dsimp only at hRet
          cases args with
          | nil => exact allocStep_preserves_externals hRet
          | cons _ _ => cases hRet
      | str s =>
          cases hReuse
          unfold stringLiteralReuse at hRet; dsimp only at hRet
          cases args with
          | nil => exact allocStep_preserves_externals hRet
          | cons _ _ => cases hRet
      | _ => simp [FirTalos.Concrete.reuseStep?] at hReuse
  | allocCtor info fields _ =>
      cases hReuse
      unfold allocCtorReuse at hRet; dsimp only at hRet
      split at hRet
      · split at hRet
        · exact allocStep_preserves_externals hRet
        · cases hRet
      · cases hRet
  | partialApply function arity fixed fields _ =>
      cases hReuse
      unfold partialApplyReuse at hRet; dsimp only at hRet
      split at hRet
      · split at hRet
        · exact allocStep_preserves_externals hRet
        · cases hRet
      · cases hRet
  | box scalar _ =>
      simp only [FirTalos.Concrete.reuseStep?, Option.map_eq_some_iff] at hReuse
      obtain ⟨k, _, rfl⟩ := hReuse
      unfold boxReuse at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals first | cases hRet | exact allocStep_preserves_externals hRet
  | dec amount check _ =>
      cases hReuse
      unfold decrementReuse at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals first | cases hRet | exact (releaseStep_preserves_externals hRet).trans rfl
  | delete =>
      cases hReuse
      unfold deleteReuse at hRet; dsimp only at hRet
      repeat' split at hRet
      all_goals first | cases hRet | exact (releaseStep_preserves_externals hRet).trans rfl
  | _ => simp [FirTalos.Concrete.reuseStep?] at hReuse

private theorem hostFnIn?_preserves_externals {reuse : FirTalos.Concrete.Hosting} {op : RuntimeOp} {hf : Wasm.HostFn Host}
    (hSel : FirTalos.Concrete.hostFnIn? reuse op = some hf) : HostPreservesExternals hf := by
  cases reuse with
  | frontier => exact hostFn?_preserves_externals hSel
  | lists guard =>
      simp only [FirTalos.Concrete.hostFnIn?, FirTalos.Concrete.reusingFn?, Option.map_map, Option.map_eq_some_iff] at hSel
      obtain ⟨f0, hF0, rfl⟩ := hSel
      intro before args vals after hRet
      replace hRet := (Hosting.wrap_returns (guard := guard) hRet).2
      cases hR : FirTalos.Concrete.reuseStep? op with
      | none =>
          rw [hR] at hRet
          exact hostFn?_preserves_externals hF0 hRet
      | some invFn =>
          rw [hR] at hRet
          exact reuseStep?_preserves_externals hR hRet

private theorem resolvedHosts_preserves_externals {reuse : FirTalos.Concrete.Hosting}
    {source : Fir.Wasm.Module} {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts) :
    ∀ {idx : Nat} {hf}, hosts.env.funcs[idx]? = some hf → HostPreservesExternals hf := by
  intro idx hf hSel
  have hCount := FirTalos.Concrete.resolveHosts_preserves_import_count resolved
  have hIn : idx < source.imports.size := by
    have h1 := (List.getElem?_eq_some_iff.mp hSel).1
    simpa [FirTalos.Concrete.ResolvedHosts.env, hCount] using h1
  have hImpAt : source.imports[idx]? = some source.imports[idx] := Array.getElem?_eq_getElem hIn
  obtain ⟨host, hHostAt, _⟩ := FirTalos.Concrete.resolveHosts_import_key_at resolved hImpAt
  have hHfEq : hf = host.function := by
    have hMap : hosts.env.funcs[idx]? = some host.function := by
      simp [FirTalos.Concrete.ResolvedHosts.env, hHostAt]
    exact Option.some.inj (hSel.symm.trans hMap)
  subst hf
  cases hKey : source.imports[idx].key with
  | runtime op =>
      obtain ⟨host', hHostAt', hFnSel, _⟩ :=
        FirTalos.Concrete.resolveHostsIn_runtime_at resolved hImpAt hKey
      have hSame : host' = host := Option.some.inj (hHostAt'.symm.trans hHostAt)
      subst hSame
      intro _ _ _ _ hRet
      exact hostFnIn?_preserves_externals hFnSel hRet
  | external declName =>
      obtain ⟨types, resKind?, host', _, _, _, hHostAt', hEqFn⟩ :=
        FirTalos.Concrete.resolveHostsIn_external_at resolved hImpAt hKey
      have hSame : host' = host := Option.some.inj (hHostAt'.symm.trans hHostAt)
      subst hSame
      rw [hEqFn]
      cases resKind? with
      | none =>
          intro before args vals after hRet
          unfold externalVoidFn externalVoidStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          rfl
      | some rk =>
          intro before args vals after hRet
          unfold externalFn externalStep at hRet; dsimp only at hRet
          repeat' split at hRet
          all_goals cases hRet
          rfl

/-- Every live step of `returnMachine` under resolved hosts (with or without reuse)
preserves `store.host.externals`. -/
theorem returnMachine_step_preserves_externals {reuse : FirTalos.Concrete.Hosting}
    {source : Fir.Wasm.Module} {spell : Name → String} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome}
    (_adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    {k : Nat} {st next : StructuredWasmState Host}
    (hStep : returnMachine cache trap target.wasmModule hosts.env k st = .inr next) :
    next.store.host.externals = st.store.host.externals := by
  rcases st with ⟨store, ctrl, frames⟩
  unfold returnMachine targetStepWithTerminal at hStep
  dsimp only at hStep
  split at hStep
  · cases hStep
  · cases hStep
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep; rfl
  · cases hStep
  · cases hStep; rfl
  · cases hStep
  · cases hStep; rfl
  · cases hStep
  · rename_i locals p r thenBody elseBody rest
    rcases locals with ⟨ps, ls, vals⟩
    cases vals with
    | nil => cases hStep
    | cons v vs =>
        cases v with
        | i32 c =>
            dsimp only at hStep; split at hStep <;> (cases hStep; rfl)
        | _ => cases hStep
  · cases hStep
  · cases hStep; rfl
  · cases hStep; rfl
  · rename_i locals callId rest
    cases hImp : target.wasmModule.imports[callId]? with
    | some imp =>
        rw [hImp] at hStep
        cases hExec : Wasm.execOne 1 target.wasmModule store locals (.call callId) hosts.env with
        | Fallthrough nextStore nextLocals =>
            rw [hExec] at hStep
            cases hStep
            cases hFn : hosts.env.funcs[callId]? with
            | none => simp [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hFn] at hExec
            | some hf =>
                simp only [Wasm.execOne.eq_def, Wasm.run.eq_def, hImp, hFn] at hExec
                cases hInv : hf.invoke store (locals.values.take imp.params.length).reverse with
                | Return vs st' =>
                    rw [hInv] at hExec; dsimp only at hExec
                    cases hExec
                    exact resolvedHosts_preserves_externals resolved hFn hInv
                | Trap st' msg => rw [hInv] at hExec; cases hExec
                | Throw st' tag args => rw [hInv] at hExec; cases hExec
        | _ => rw [hExec] at hStep; cases hStep
    | none =>
        rw [hImp] at hStep
        cases hFn : target.wasmModule.funcs[callId - target.wasmModule.imports.length]? with
        | some fn => rw [hFn] at hStep; cases hStep; rfl
        | none => rw [hFn] at hStep; cases hStep
  · rename_i locals inst rest _ _ _ _ _ _ _ _ _
    split at hStep
    · rename_i hAt
      cases hExec : Wasm.execOne 1 target.wasmModule store locals inst hosts.env with
      | Fallthrough nextStore nextLocals =>
          rw [hExec] at hStep; cases hStep
          rw [execOne_hostedAtomic_preserves_host hAt hExec]
      | _ => rw [hExec] at hStep; cases hStep
    · cases hStep

/-- Any reachable `returnMachine` state inherits `initial.store.host.externals`. -/
theorem returnMachine_atTime_preserves_externals {reuse : FirTalos.Concrete.Hosting}
    {source : Fir.Wasm.Module} {spell : Name → String} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts} {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    {initial s : StructuredWasmState Host} {t : Nat}
    (hAt : atTime (returnMachine cache trap target.wasmModule hosts.env) initial t = .inr s) :
    s.store.host.externals = initial.store.host.externals := by
  induction t generalizing s with
  | zero => simp [atTime] at hAt; subst s; rfl
  | succ k ih =>
      rw [atTime_succ] at hAt
      cases hPrev : atTime (returnMachine cache trap target.wasmModule hosts.env) initial k with
      | inl b => rw [hPrev] at hAt; cases hAt
      | inr mid =>
          rw [hPrev] at hAt
          exact (returnMachine_step_preserves_externals adapted resolved hAt).trans (ih hPrev)

/-- Replacing the concrete runtime leaves Wasm globals (and hence `readInstance`) unchanged. -/
theorem readInstance_replaceRuntime (art : HostedArtifact) (init : TargetInit)
    (store : Wasm.Store Host) (rt : ConcreteRuntimeState) :
    readInstance art init (replaceRuntime store rt) = readInstance art init store := by
  have go : ∀ (decls : List (Name × AbiKind)) (idx : Nat),
      readDeclaredCachesFrom decls (replaceRuntime store rt) idx =
        readDeclaredCachesFrom decls store idx := by
    intro decls; induction decls with
    | nil => intro _; rfl
    | cons d rest ih =>
        intro idx; rcases d with ⟨name, kind⟩
        simp only [readDeclaredCachesFrom, ih (idx + 1)]; rfl
  unfold readInstance readDeclaredCaches; dsimp only; rw [go]

/-- `Ownership` + `LeafPost` preserve every live persistent cell verbatim
(all 5 `HeapCell` fields: `object`, `rc`, `persistent`, `frozen`, `live`). -/
theorem persistentPreserved_of_leafPost
    {mod : Spec.Module} {rt : Spec.Runtime .bits32} {caller : Spec.Roots}
    {q : Spec.Request .bits32} {o : Spec.OpenSlots}
    {v : Spec.Value .bits32} {h : Spec.Heap .bits32} {w : Nat} {report : Option String}
    (owns : Spec.Ownership mod rt (Spec.requestRoots caller q) o)
    (post : Spec.LeafPost mod rt caller q o v h w report) :
    PersistentPreserved rt.heap h := by
  intro l c hAt hLive hPers
  have hProt : Spec.Protected rt.heap o caller q l :=
    .permanent hAt hLive (.inl hPers)
  obtain ⟨d, hAtD, hLiveD, hObjD, hPersD, _⟩ := post.immutable l c hAt hLive hProt
  have hPersD' : d.persistent = true := hPersD hPers
  have hCohC := (owns.coherent l c hAt hLive).2
  have hCohD := (post.preserved.coherent l d hAtD hLiveD).2
  have hCFrozRc : c.frozen = false ∧ c.rc = 0 := by
    rcases hCohC with ⟨_, hf, hr⟩ | ⟨hp, _, _⟩ | ⟨hp, _, _⟩
    · exact ⟨hf, hr⟩
    · rw [hPers] at hp; cases hp
    · rw [hPers] at hp; cases hp
  have hDFrozRc : d.frozen = false ∧ d.rc = 0 := by
    rcases hCohD with ⟨_, hf, hr⟩ | ⟨hp, _, _⟩ | ⟨hp, _, _⟩
    · exact ⟨hf, hr⟩
    · rw [hPersD'] at hp; cases hp
    · rw [hPersD'] at hp; cases hp
  have hEq : d = c := by
    cases c; cases d
    simp only at hObjD hLive hLiveD hPers hPersD' hCFrozRc hDFrozRc
    cases hObjD; cases hCFrozRc.1; cases hCFrozRc.2; cases hDFrozRc.1; cases hDFrozRc.2
    cases hLive; cases hLiveD; cases hPers; cases hPersD'; rfl
  rw [hEq] at hAtD; exact hAtD

private theorem impureType_beq_iff (a b : ImpureType) : (a == b) = true ↔ a = b := by
  cases a with
  | scalar s1 =>
      cases b with
      | scalar s2 => cases s1 <;> cases s2 <;> decide
      | _ => cases s1 <;> decide
  | _ =>
      cases b with
      | scalar s2 => cases s2 <;> decide
      | _ => decide

/-- Automatic `Spec.checkedValue` discharge whenever `calleeTy.refines letTy = true`
and `letTy` is neither `.erased` nor `.void`. -/
theorem checkedValue_of_refines {v : Spec.Value .bits32} {calleeTy letTy : ImpureType}
    (hMatch : v.matchesType calleeTy = true)
    (hRef : calleeTy.refines letTy = true)
    (hNotEr : letTy ≠ .erased) (hNotVoid : letTy ≠ .void) :
    Spec.checkedValue v letTy = .ok v := by
  have hCond : (letTy == .erased || letTy == .void) = false := by
    cases letTy <;> first | exact False.elim (hNotEr rfl) | exact False.elim (hNotVoid rfl) | rfl
  have hLetMatch : v.matchesType letTy = true := by
    cases v with
    | erased =>
        cases calleeTy <;> cases letTy <;>
          simp_all [Spec.Value.matchesType, ImpureType.refines, impureType_beq_iff,
            ImpureType.isObjectField, bne, Bool.eq_false_iff]
    | scalar sv =>
        cases calleeTy with
        | scalar t1 =>
            cases letTy with
            | scalar t2 =>
                have hT1 : sv.type = t1 := by
                  cases sv <;> cases t1 <;> first | rfl | cases hMatch
                have hT2 : t1 = t2 := by
                  cases t1 <;> cases t2 <;> first | rfl | cases hRef
                subst hT1; subst hT2; exact hMatch
            | _ => cases t1 <;> cases hRef
        | _ => cases sv <;> cases hMatch
    | object ref =>
        cases ref with
        | heap _ =>
            cases calleeTy <;> cases letTy <;>
              simp_all [Spec.Value.matchesType, ImpureType.refines, impureType_beq_iff]
        | tagged _ _ =>
            cases calleeTy <;> cases letTy <;>
              simp_all [Spec.Value.matchesType, ImpureType.refines, impureType_beq_iff]
  simp [Spec.checkedValue, hCond, hLetMatch, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]

private theorem hiddenWorld_push_visible
    {obs : ConcreteExternalEvent → Option Observed} {initWorld newWorld : Nat}
    {tr : Array ConcreteExternalEvent} {eNew : ConcreteExternalEvent}
    (hW : eNew.worldAfter = newWorld)
    (hVis : ∃ o, obs eNew = some o) :
    ∀ (i : Nat), i ≤ (tr.push eNew).size →
      (∀ j, i ≤ j → (hj : j < (tr.push eNew).size) → obs (tr.push eNew)[j] = none) →
      (match i with
       | 0 => initWorld
       | k + 1 =>
         match (tr.push eNew)[k]? with
         | some e => e.worldAfter
         | none => initWorld) = newWorld := by
  intro i hi hHidden
  rw [Array.size_push] at hi
  by_cases hTop : i = tr.size + 1
  · subst hTop
    simp only [Array.getElem?_push, ↓reduceIte, hW]
  · exfalso
    have hLe : i ≤ tr.size := by omega
    have hLt : tr.size < (tr.push eNew).size := by simp
    have hNone := hHidden tr.size hLe hLt
    simp only [Array.getElem_push_eq] at hNone
    obtain ⟨o, hO⟩ := hVis
    rw [hO] at hNone; cases hNone

private theorem hiddenWorld_push_silent
    {obs : ConcreteExternalEvent → Option Observed} {initWorld oldWorld newWorld : Nat}
    {tr : Array ConcreteExternalEvent} {eNew : ConcreteExternalEvent}
    (hPrev : ∀ (i : Nat), i ≤ tr.size →
      (∀ j, i ≤ j → (hj : j < tr.size) → obs tr[j] = none) →
      (match i with
       | 0 => initWorld
       | k + 1 =>
         match tr[k]? with
         | some e => e.worldAfter
         | none => initWorld) = oldWorld)
    (hW : eNew.worldAfter = newWorld)
    (hSame : newWorld = oldWorld) :
    ∀ (i : Nat), i ≤ (tr.push eNew).size →
      (∀ j, i ≤ j → (hj : j < (tr.push eNew).size) → obs (tr.push eNew)[j] = none) →
      (match i with
       | 0 => initWorld
       | k + 1 =>
         match (tr.push eNew)[k]? with
         | some e => e.worldAfter
         | none => initWorld) = newWorld := by
  intro i hi hHidden
  rw [Array.size_push] at hi
  by_cases hTop : i = tr.size + 1
  · subst hTop; simp only [Array.getElem?_push, ↓reduceIte, hW]
  · have hLe : i ≤ tr.size := by omega
    have hSub : ∀ j, i ≤ j → (hj : j < tr.size) → obs tr[j] = none := by
      intro j hij hj
      have hPush := hHidden j hij (by rw [Array.size_push]; omega)
      simpa [Array.getElem_push_lt hj] using hPush
    have hOld := hPrev i hLe hSub
    rw [hSame]
    cases i with
    | zero => exact hOld
    | succ k =>
        have hkLt : k < tr.size := by omega
        simpa [Array.getElem?_push, hkLt, Nat.ne_of_lt hkLt] using hOld

/-! ## External Import Resolution & Validation -/

/-- Structural correspondence between `.extern` declarations in `mod.program` and
external imports in `art.symbolic.imports`. Proved unconditionally for every
`CompiledArtifact FirTalos.hostedBackend` by `ExternalImportMap.of_compiled`. -/
def ExternalImportMap (mod : Spec.Module) (art : HostedArtifact) : Prop :=
  ∀ (callee : Name) (calleeDecl : Spec.Decl) (attr : ExternAttrData),
    mod.program.findDecl? callee = some calleeDecl →
    calleeDecl.value = .extern attr →
    ∃ (idx : Nat) (sourceImport : Fir.Wasm.Import),
      art.symbolic.imports[idx]? = some sourceImport ∧
      sourceImport.key = .external callee ∧
      sourceImport.externalTypes? = some {
        params := calleeDecl.params.map (·.type)
        result := calleeDecl.type
        isPanicCore := Spec.isPanicCore callee attr }

private theorem route_preserves_imports {source routed : Fir.Wasm.Module} {entries : Array Name}
    (hRoute : Fir.Wasm.Emit.CachedExport.route source entries = .ok routed) :
    routed.imports = source.imports := by
  unfold Fir.Wasm.Emit.CachedExport.route at hRoute
  rw [← Array.foldlM_toList] at hRoute
  have go : ∀ (ns : List Name) (m0 m1 : Fir.Wasm.Module),
      ns.foldlM routeOne m0 = .ok m1 → m1.imports = m0.imports := by
    intro ns; induction ns with
    | nil => intro m0 m1 h; simp [pure, Except.pure] at h; subst m1; rfl
    | cons n rest ih =>
        intro m0 m1 h
        rw [List.foldlM_cons] at h
        obtain ⟨mid, hOne, hRest⟩ := bind_success h
        have hMidImp : mid.imports = m0.imports := by
          unfold routeOne at hOne
          dsimp only at hOne
          cases hSlot : m0.initializers.findIdx? (· == n) with
          | none => rw [hSlot] at hOne; cases hOne; rfl
          | some slot =>
              rw [hSlot] at hOne
              cases hIdx : m0.functions.findIdx? (·.name == n) with
              | none => rw [hIdx] at hOne; cases hOne; rfl
              | some index =>
                  rw [hIdx] at hOne; dsimp only at hOne
                  cases hKind : singletonResult? m0.functions[index]!.results with
                  | none => rw [hKind] at hOne; cases hOne
                  | some kind =>
                      rw [hKind] at hOne; dsimp only at hOne
                      split at hOne
                      · cases hBodyMatch : m0.functions[index]!.body with
                        | nil => rw [hBodyMatch] at hOne; cases hOne; rfl
                        | cons hd tl =>
                            rw [hBodyMatch] at hOne
                            cases tl with
                            | nil => cases hOne; rfl
                            | cons hd2 tl2 =>
                                cases hd2 with
                                | ifElse th el =>
                                    cases th with
                                    | nil =>
                                        cases el with
                                        | nil => cases hOne; rfl
                                        | cons e1 er =>
                                            cases e1 with
                                            | call ct =>
                                                cases ct with
                                                | runtime _ => cases hOne; rfl
                                                | declaration target =>
                                                    dsimp only at hOne
                                                    split at hOne <;>
                                                      (simp only [pure, Except.pure, Except.ok.injEq] at hOne; subst mid; rfl)
                                            | _ => cases hOne; rfl
                                    | cons _ _ => cases hOne; rfl
                                | _ => cases hOne; rfl
                      · cases hOne
        exact (ih mid m1 hRest).trans hMidImp
  exact go entries.toList source routed hRoute

private theorem filterMapM_extern_mem
    {decls : List Spec.Decl} {exts : List Fir.Wasm.Import}
    {d : Spec.Decl} {attr : ExternAttrData}
    (hFilt : decls.filterMapM (fun decl =>
      match decl.value with
      | .extern _ =>
          match Fir.Wasm.externalImport decl with
          | .ok import_ => Except.ok (some import_)
          | .error error => Except.error (CompileError.abi error)
      | .code _ => pure none) = .ok exts)
    (hMem : d ∈ decls) (hExt : d.value = .extern attr) :
    ∃ imp ∈ exts, Fir.Wasm.externalImport d = .ok imp := by
  induction decls generalizing exts with
  | nil => cases hMem
  | cons head rest ih =>
      rw [List.filterMapM_cons] at hFilt
      obtain ⟨opt, hHead, hFilt⟩ := bind_success hFilt
      rcases List.mem_cons.mp hMem with rfl | hInRest
      · simp only [hExt] at hHead
        cases hEI : Fir.Wasm.externalImport d with
        | error e => rw [hEI] at hHead; cases hHead
        | ok imp =>
            rw [hEI] at hHead
            simp only [Except.ok.injEq] at hHead; subst opt
            obtain ⟨tailExts, _, hRes⟩ := bind_success hFilt
            simp only [pure, Except.pure, Except.ok.injEq] at hRes; subst exts
            exact ⟨imp, List.mem_cons_self, rfl⟩
      · cases opt with
        | none =>
            exact ih hFilt hInRest
        | some headImp =>
            obtain ⟨tailExts, hTail, hRes⟩ := bind_success hFilt
            simp only [pure, Except.pure, Except.ok.injEq] at hRes; subst exts
            obtain ⟨imp, hImpMem, hEI⟩ := ih hTail hInRest
            exact ⟨imp, List.mem_cons_of_mem _ hImpMem, hEI⟩

/-- Every compiled hosted artifact unconditionally satisfies `ExternalImportMap`. -/
theorem ExternalImportMap.of_compiled {mod : Spec.Module} {entries : Array Name} {entry : Name}
    (art : CompiledArtifact FirTalos.hostedBackend mod.program entries entry) :
    ExternalImportMap mod art.artifact := by
  intro callee calleeDecl attr hFind hExtern
  have hMem : calleeDecl ∈ mod.program.decls.toList := by
    simpa [Program.findDecl?] using Array.mem_of_find?_eq_some hFind
  have hName : calleeDecl.name = callee := by
    have hP := Array.find?_some hFind; simpa using hP
  obtain ⟨lowered, hLowerTC, hRoute⟩ := hostedCompile_lower_and_route art.compiled
  obtain ⟨source, hLower, hImportsTC, _, _, _, _⟩ :=
    Fir.Compiler.Coverage.lowerWithTailCalls_preserves_module_tables hLowerTC
  have hImportsEq : art.artifact.symbolic.imports = source.imports :=
    (route_preserves_imports hRoute).trans hImportsTC
  unfold Fir.Wasm.lower Fir.Wasm.lowerWithClosureTargetFilter at hLower
  obtain ⟨funcs, _, hLower⟩ := bind_success hLower
  by_cases hWF : (collectRuntimeOps funcs).all RuntimeOp.abiWellFormed = true
  · simp only [hWF, ↓reduceIte] at hLower
    obtain ⟨extImports, hExtFilt, hLower⟩ := bind_success hLower
    simp only [pure, Except.pure, Except.ok.injEq] at hLower
    have hSrcImp : source.imports =
        (collectRuntimeOps funcs).mapIdx Fir.Wasm.runtimeImport ++ extImports := by
      rw [← hLower]
    let extFn : Spec.Decl → Except CompileError (Option Fir.Wasm.Import) := fun decl =>
      match decl.value with
      | .extern _ =>
          match Fir.Wasm.externalImport decl with
          | .ok import_ => Except.ok (some import_)
          | .error error => Except.error (CompileError.abi error)
      | .code _ => pure none
    have hListFilt : mod.program.decls.toList.filterMapM extFn = .ok extImports.toList := by
      have hExtFilt' : mod.program.decls.filterMapM extFn = .ok extImports := hExtFilt
      have hArr := Array.toList_filterMapM (f := extFn) (xs := mod.program.decls)
      rw [hExtFilt'] at hArr
      exact hArr.symm
    obtain ⟨imp, hImpMem, hEI⟩ := filterMapM_extern_mem hListFilt hMem hExtern
    have hInArt : imp ∈ art.artifact.symbolic.imports.toList := by
      rw [hImportsEq, hSrcImp, Array.toList_append]
      exact List.mem_append_right _ hImpMem
    obtain ⟨idx, hLt, hAt⟩ := List.mem_iff_getElem.mp hInArt
    have hKeyTypes : imp.key = .external callee ∧ imp.externalTypes? = some {
        params := calleeDecl.params.map (·.type)
        result := calleeDecl.type
        isPanicCore := Spec.isPanicCore callee attr } := by
      unfold Fir.Wasm.externalImport at hEI
      obtain ⟨sig, _, hEI⟩ := bind_success hEI
      simp only [pure, Except.pure, Except.ok.injEq] at hEI
      rw [← hEI, hExtern, hName]; exact ⟨rfl, rfl⟩
    refine ⟨idx, imp, ?_, hKeyTypes.1, hKeyTypes.2⟩
    have hLtA : idx < art.artifact.symbolic.imports.size := by simpa using hLt
    rw [Array.getElem?_eq_getElem hLtA]
    exact congrArg some (by simpa using hAt)
  · have hWFf : (collectRuntimeOps funcs).all RuntimeOp.abiWellFormed = false := by
      cases h : (collectRuntimeOps funcs).all RuntimeOp.abiWellFormed <;> simp_all
    simp [hWFf, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hLower

private theorem validateModule_importKeys_nodup {source : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule source = .ok ()) :
    (source.imports.toList.map (·.key)).Nodup := by
  unfold Fir.Wasm.validateModule at hValid
  obtain ⟨_, shape, _⟩ := validator_bind_ok hValid
  cases hDup : firstDuplicateIndexed? (source.imports.map (·.key)) with
  | some dup =>
      simp only [validateModuleShapeWithIndex, hDup, shape_throw] at shape
      repeat' first
        | contradiction
        | (obtain ⟨_, _, shape⟩ := validator_bind_ok shape)
        | (split at shape)
  | none =>
      have hNd := firstDuplicateIndexed?_none_nodup _ hDup
      simpa [Array.toList_map] using hNd

private theorem validateModule_external_and_func_disjoint {source : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule source = .ok ()) :
    ((source.imports.filterMap (·.declaration?)) ++ (source.functions.map (·.name))).toList.Nodup :=
  declarationNames_nodup hValid

private theorem validateModule_external_signature {source : Fir.Wasm.Module}
    (hValid : Fir.Wasm.validateModule source = .ok ())
    {idx : Nat} {sourceImport : Fir.Wasm.Import} {declName : Name}
    (hAt : source.imports[idx]? = some sourceImport)
    (hKey : sourceImport.key = .external declName) :
    ∃ types, sourceImport.externalTypes? = some types ∧
      types.signature = .ok sourceImport.signature := by
  have hPref := validateImportPrefix_ok_of_validateModule hValid
  have hRuntimeExp : ∀ imp ∈ (source.runtimeOperations.mapIdx Fir.Wasm.runtimeImport).toList,
      ∃ op, imp.key = .runtime op ∧ imp.signature = op.signature := by
    intro imp hMem
    have hMemA : imp ∈ source.runtimeOperations.mapIdx Fir.Wasm.runtimeImport :=
      Array.mem_toList_iff.mp hMem
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hMemA
    have hjOp : j < source.runtimeOperations.size := by simpa using hj
    simp only [Array.getElem_mapIdx, Fir.Wasm.runtimeImport]
    exact ⟨source.runtimeOperations[j]'hjOp, rfl, rfl⟩
  obtain ⟨rows, suffix, hSplit, _, hRows, hSuf⟩ :=
    validateImportPrefix_runtime_decompose hRuntimeExp hPref
  have hMem : sourceImport ∈ source.imports.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_getElem? hAt)
  rw [hSplit] at hMem
  rcases List.mem_append.mp hMem with hInRows | hInSuf
  · obtain ⟨row, hRowMem, rfl⟩ := List.mem_map.mp hInRows
    have hR := (hRows row hRowMem).1
    rw [hKey] at hR; cases hR
  · obtain ⟨d', types, hK', hT', hSig'⟩ := hSuf sourceImport hInSuf
    exact ⟨types, hT', hSig'⟩

private theorem externalImport_at_callIndex {source : Fir.Wasm.Module}
    {fn : Fir.Wasm.Function} {checkLabels : List Fir.Wasm.LabelTarget}
    {callee : Name} {idx callIndex : Nat} {sourceImport : Fir.Wasm.Import}
    (hValid : Fir.Wasm.validateModule source = .ok ())
    (hAt : source.imports[idx]? = some sourceImport)
    (hKey : sourceImport.key = .external callee)
    (hCall : callIndex? source (.declaration callee) = some callIndex) :
    callIndex = idx ∧
    (∃ types, sourceImport.externalTypes? = some types ∧
      types.signature = .ok sourceImport.signature) ∧
    (fnCheckContextWithLabels source fn checkLabels).callSignature? (.declaration callee) =
      some sourceImport.signature := by
  have hNdKeys := validateModule_importKeys_nodup hValid
  have hNdDecl := validateModule_external_and_func_disjoint hValid
  have hDeclAt : sourceImport.declaration? = some callee := by
    simp [Fir.Wasm.Import.declaration?, hKey]
  have hIdxLt : idx < source.imports.size := (Array.getElem?_eq_some_iff.mp hAt).1
  have hKeyUnique : ∀ j (impJ : Fir.Wasm.Import),
      source.imports[j]? = some impJ → impJ.declaration? = some callee → j = idx := by
    intro j impJ hJ hDJ
    have hKJ : impJ.key = .external callee := by
      unfold Fir.Wasm.Import.declaration? at hDJ
      cases hk : impJ.key <;> simp [hk] at hDJ
      subst hDJ; rfl
    have hJLt : j < source.imports.size := (Array.getElem?_eq_some_iff.mp hJ).1
    have hListEq : (source.imports.toList.map (·.key))[j]'(by simp [hJLt]) =
        (source.imports.toList.map (·.key))[idx]'(by simp [hIdxLt]) := by
      have h1 : source.imports[j] = impJ := by
        rw [Array.getElem?_eq_getElem hJLt] at hJ; exact Option.some.inj hJ
      have h2 : source.imports[idx] = sourceImport := by
        rw [Array.getElem?_eq_getElem hIdxLt] at hAt; exact Option.some.inj hAt
      simp [h1, h2, hKJ, hKey]
    exact (List.Nodup.getElem_inj_iff hNdKeys).mp hListEq
  have hFindImp : findImportTarget? source (.declaration callee) = some idx := by
    unfold findImportTarget?
    cases hF : source.imports.findIdx? (fun imp => imp.declaration? == some callee) with
    | none =>
        have hSome : (source.imports.findIdx? (fun imp => imp.declaration? == some callee)).isSome = true := by
          rw [Array.findIdx?_isSome]
          exact Array.any_eq_true'.mpr ⟨sourceImport, Array.mem_of_getElem? hAt, by simp [hDeclAt]⟩
        simp [hF] at hSome
    | some j =>
        have hJLt : j < source.imports.size := by
          have := Array.findIdx?_eq_some_iff_getElem.mp hF
          exact this.1
        have hPred : (source.imports[j].declaration? == some callee) = true :=
          (Array.findIdx?_eq_some_iff_getElem.mp hF).2.1
        have hEq := hKeyUnique j source.imports[j] (Array.getElem?_eq_getElem hJLt)
          (beq_iff_eq.mp hPred)
        subst hEq; rfl
  have hCallEq : callIndex = idx := by
    simp only [callIndex?, hFindImp, HOrElse.hOrElse, OrElse.orElse, Option.orElse_some,
      Option.some.injEq] at hCall
    exact hCall.symm
  have hSigFact := validateModule_external_signature hValid hAt hKey
  have hNoFunc : ∀ f ∈ source.functions.toList, f.name ≠ callee := by
    intro f hf hNameEq
    have hInExt : callee ∈ (source.imports.filterMap (·.declaration?)).toList := by
      have hMemL : sourceImport ∈ source.imports.toList :=
        Array.mem_toList_iff.mpr (Array.mem_of_getElem? hAt)
      rw [Array.toList_filterMap]
      exact List.mem_filterMap.mpr ⟨sourceImport, hMemL, hDeclAt⟩
    have hInFn : callee ∈ (source.functions.map (·.name)).toList := by
      rw [Array.toList_map]
      exact List.mem_map.mpr ⟨f, hf, hNameEq⟩
    rw [Array.toList_append] at hNdDecl
    exact (List.nodup_append.mp hNdDecl).2.2 callee hInExt callee hInFn rfl
  have hCallSig : (fnCheckContextWithLabels source fn checkLabels).callSignature? (.declaration callee) =
      some sourceImport.signature := by
    simp only [fnCheckContextWithLabels, fnCheckContext, validationContext,
      CheckContext.callSignature?, CheckIndex.callSignature?, Fir.Wasm.Module.checkIndex]
    have hFoldFuncs : ∀ (fs : List Fir.Wasm.Function) (m : Std.HashMap Name Signature),
        (∀ f ∈ fs, f.name ≠ callee) →
        (fs.foldl (fun calls function => insertDeclarationCall calls function.name function.signature) m).get? callee =
          m.get? callee := by
      intro fs; induction fs with
      | nil => intro m _; rfl
      | cons f rest ih =>
          intro m hAll
          rw [List.foldl_cons, ih _ (fun g hg => hAll g (List.mem_cons_of_mem _ hg))]
          unfold insertDeclarationCall
          have hNe : f.name ≠ callee := hAll f List.mem_cons_self
          have hBeq : (f.name == callee) = false := beq_false_of_ne hNe
          split
          · rfl
          · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?]
            simp [Std.HashMap.getElem?_insert, hBeq]
    rw [← Array.foldl_toList, hFoldFuncs _ _ hNoFunc]
    rw [← Array.foldl_toList]
    have hFoldImps : ∀ (imps : List Fir.Wasm.Import) (m : Std.HashMap Name Signature),
        (m.get? callee = none ∨ m.get? callee = some sourceImport.signature) →
        (∀ imp ∈ imps, imp.declaration? = some callee → imp.signature = sourceImport.signature) →
        ((∃ imp ∈ imps, imp.declaration? = some callee) ∨ m.get? callee = some sourceImport.signature) →
        (imps.foldl (fun calls import_ =>
          match import_.declaration? with
          | some n => insertDeclarationCall calls n import_.signature
          | none => calls) m).get? callee = some sourceImport.signature := by
      intro imps; induction imps with
      | nil =>
          intro m _ _ hOr
          rcases hOr with ⟨_, hm, _⟩ | hm
          · cases hm
          · exact hm
      | cons imp rest ih =>
          intro m hInv hSame hOr
          rw [List.foldl_cons]
          cases hD : imp.declaration? with
          | none =>
              apply ih m hInv (fun x hx => hSame x (List.mem_cons_of_mem _ hx))
              rcases hOr with ⟨x, hx, hxD⟩ | hm
              · rcases List.mem_cons.mp hx with rfl | hxRest
                · rw [hD] at hxD; cases hxD
                · exact .inl ⟨x, hxRest, hxD⟩
              · exact .inr hm
          | some n =>
              by_cases hEqN : n = callee
              · subst n
                have hSigEq := hSame imp List.mem_cons_self hD
                have hInserted : (insertDeclarationCall m callee imp.signature).get? callee =
                    some sourceImport.signature := by
                  unfold insertDeclarationCall
                  split
                  · next hCont =>
                      rcases hInv with hNone | hSome
                      · exfalso
                        rw [Std.HashMap.get?_eq_getElem?] at hNone
                        have hC := Std.HashMap.contains_eq_isSome_getElem? (m := m) (a := callee)
                        rw [hNone] at hC; simp_all
                      · exact hSome
                  · rw [Std.HashMap.get?_eq_getElem?]
                    simp [hSigEq]
                exact ih _ (.inr hInserted) (fun x hx => hSame x (List.mem_cons_of_mem _ hx)) (.inr hInserted)
              · have hBeq : (n == callee) = false := beq_false_of_ne hEqN
                have hKeep : (insertDeclarationCall m n imp.signature).get? callee = m.get? callee := by
                  unfold insertDeclarationCall
                  split
                  · rfl
                  · rw [Std.HashMap.get?_eq_getElem?, Std.HashMap.get?_eq_getElem?]
                    simp [Std.HashMap.getElem?_insert, hBeq]
                apply ih _ (by rw [hKeep]; exact hInv) (fun x hx => hSame x (List.mem_cons_of_mem _ hx))
                rcases hOr with ⟨x, hx, hxD⟩ | hm
                · rcases List.mem_cons.mp hx with rfl | hxRest
                  · rw [hD] at hxD; exact False.elim (hEqN (Option.some.inj hxD))
                  · exact .inl ⟨x, hxRest, hxD⟩
                · exact .inr (by rw [hKeep]; exact hm)
    apply hFoldImps
    · left; rw [Std.HashMap.get?_eq_getElem?]; simp
    · intro imp hMem hD
      obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hMem
      have hjA : j < source.imports.size := by simpa using hj
      have hJAt : source.imports[j]? = some imp := by
        rw [Array.getElem?_eq_getElem hjA]; exact congrArg some (by simpa using hEq)
      have hJEq := hKeyUnique j imp hJAt hD
      subst hJEq
      have hSameImp := Option.some.inj (hJAt.symm.trans hAt)
      rw [hSameImp]
    · left
      exact ⟨sourceImport, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hAt), hDeclAt⟩
  exact ⟨hCallEq, hSigFact, hCallSig⟩

private theorem externalTypes_signature_params_list
    {ps : List Spec.Param} {resExpr : Expr} {isPanic : Bool} {sig : Signature}
    (hSig : ({ params := ps.toArray.map (·.type), result := resExpr, isPanicCore := isPanic } :
      ExternalTypes).signature = .ok sig) :
    (∀ (i : Nat) (p : Spec.Param) (t : ImpureType),
      ps[i]? = some p → ImpureType.ofExpr? p.type = some t →
      sig.params[i]? = some ((impureTypeToAbiKind? t).getD .erased)) ∧
    sig.params.size = ps.length ∧
    Fir.Wasm.resultKinds resExpr = .ok sig.results := by
  unfold ExternalTypes.signature at hSig
  obtain ⟨paramsOut, hFold, hSig⟩ := bind_success hSig
  obtain ⟨resOut, hRes, hEq⟩ := bind_success hSig
  simp only [pure, Except.pure, Except.ok.injEq] at hEq
  subst sig
  rw [← Array.foldlM_toList, Array.toList_map] at hFold
  have hFoldList : (ps.map (·.type)).foldlM (fun params type => do
      match ← abiKind? type with
      | some kind => return params.push kind
      | none => return params.push .erased) #[] = .ok paramsOut := by
    exact hFold
  have go : ∀ (qs : List Spec.Param) (acc out : Array AbiKind),
      (qs.map (·.type)).foldlM (fun params type => do
        match ← abiKind? type with
        | some kind => return params.push kind
        | none => return params.push .erased) acc = .ok out →
      out.size = acc.size + qs.length ∧
      (∀ i < acc.size, out[i]? = acc[i]?) ∧
      (∀ (i : Nat) (p : Spec.Param) (t : ImpureType),
        qs[i]? = some p → ImpureType.ofExpr? p.type = some t →
        out[acc.size + i]? = some ((impureTypeToAbiKind? t).getD .erased)) := by
    intro qs; induction qs with
    | nil =>
        intro acc out hF
        simp [pure, Except.pure] at hF; subst out
        exact ⟨by simp, fun _ _ => rfl, fun _ _ _ h _ => by simp at h⟩
    | cons q rest ih =>
        intro acc out hF
        rw [List.map_cons, List.foldlM_cons] at hF
        obtain ⟨mid, hStep, hRest⟩ := bind_success hF
        obtain ⟨ak?, hAbi, hStep⟩ := bind_success hStep
        have hMid : mid = acc.push (ak?.getD .erased) := by
          cases ak? <;> simp [pure, Except.pure] at hStep <;> exact hStep.symm
        subst mid
        obtain ⟨hSz, hPref, hTail⟩ := ih (acc.push (ak?.getD .erased)) out hRest
        refine ⟨by simp [hSz]; omega, ?_, ?_⟩
        · intro i hi
          rw [hPref i (by simp; omega)]
          rw [Array.getElem?_push]; simp [hi, Nat.ne_of_lt hi]
        · intro i p t hAt hTy
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hAt; subst p
              rw [Nat.add_zero, hPref acc.size (by simp)]
              rw [Array.getElem?_push]; simp only [↓reduceIte, Option.some.injEq]
              rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? q.type t hTy] at hAbi
              cases hAbi; rfl
          | succ i' =>
              simp only [List.getElem?_cons_succ] at hAt
              have hNext := hTail i' p t hAt hTy
              simpa [Array.size_push, Nat.add_assoc, Nat.add_comm 1 i'] using hNext
  obtain ⟨hSz, _, hElem⟩ := go ps #[] paramsOut hFoldList
  refine ⟨fun i p t hP hT => by simpa using hElem i p t hP hT, by simpa using hSz, hRes⟩

/-- Generalized physical-lane decoding supporting BOTH value-typed AND `.void`
(canonicalized to `.erased`) external parameters. -/
private theorem decodeExternalArgs_general {am : AddrMap} {ps : List Spec.Param}
    {cs : List ConcreteValue} {vs : List (Spec.Value .bits32)}
    {ks : List AbiKind} {i : Nat}
    (typed : Spec.RC.Inputs ps vs)
    (hLen : ks.length = ps.length)
    (hKinds : ∀ (j : Nat) (p : Spec.Param) (t : ImpureType),
      ps[j]? = some p → ImpureType.ofExpr? p.type = some t →
      ks[j]? = some ((impureTypeToAbiKind? t).getD .erased))
    (related : TraceRel (SpecValueRel am) cs.toArray vs.toArray) :
    decodePhysicalLanes i ks (cs.map fun c => physicalOfLane c.toLaneValue) =
      .ok (cs.map ConcreteValue.toLaneValue) := by
  induction typed generalizing i cs ks with
  | nil =>
      have hCsLen : cs.length = 0 := by simpa using related.1
      have hCsNil := List.eq_nil_of_length_eq_zero hCsLen
      have hKsNil := List.eq_nil_of_length_eq_zero hLen
      subst cs; subst ks; rfl
  | @cons p v t ps vs ty ok inputs ih =>
      cases cs with
      | nil => simpa using related.1
      | cons c cs =>
          cases ks with
          | nil => simp at hLen
          | cons k ks =>
              have head : SpecValueRel am c v := related.2 0 (by simp) (by simp)
              have rest : TraceRel (SpecValueRel am) cs.toArray vs.toArray := by
                simp only [TraceRel, List.size_toArray, List.length_cons, List.getElem_toArray] at *
                exact ⟨Nat.succ.inj related.1, fun j h₁ h₂ =>
                  related.2 (j + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)⟩
              have hK0 : k = (impureTypeToAbiKind? t).getD .erased :=
                Option.some.inj (hKinds 0 p t rfl ty)
              subst k
              have hVtEq : c.toLaneValue.valueType = ((impureTypeToAbiKind? t).getD .erased).valueType := by
                cases hAbi : impureTypeToAbiKind? t with
                | some k' =>
                    exact lane_eq (resultLane ok.matches hAbi head)
                | none =>
                    have hTVoid : t = .void := by
                      cases t with
                      | void => rfl
                      | scalar s => cases s <;> simp [impureTypeToAbiKind?] at hAbi
                      | _ => simp [impureTypeToAbiKind?] at hAbi
                    subst hTVoid
                    have hVEr : v = .erased := by
                      have hM := ok.matches
                      cases v with
                      | erased => rfl
                      | scalar s => cases s <;> cases hM
                      | object ref => cases ref <;> cases hM
                    subst hVEr
                    cases head
                    rfl
              have hLane := decodePhysicalLane_physicalOfConcreteValue
                (value := c) (kind := (impureTypeToAbiKind? t).getD .erased) hVtEq.symm
              have hDecRest := ih (i := i + 1) (Nat.succ.inj hLen)
                (fun j p' t' hP hT => hKinds (j + 1) p' t' hP hT) rest
              simp [decodePhysicalLanes, hLane, hDecRest, Bind.bind, Except.bind, pure, Except.pure]

private theorem compileDeclarationArguments_length {ctx : Fir.Wasm.Context}
    {target : Spec.Decl} {args : Array Spec.Arg}
    {code : List Instruction} {kinds : Array AbiKind}
    (ok : compileDeclarationArguments ctx target args = .ok (code, kinds)) :
    code.length = target.params.size := by
  unfold compileDeclarationArguments at ok
  by_cases hSize : args.size = target.params.size
  · simp only [bne_iff_ne, ne_eq, hSize, not_true_eq_false, ↓reduceIte] at ok
    rw [← Array.foldlM_toList] at ok
    have go : ∀ (pairs : List (Spec.Param × Spec.Arg))
        (accCode : List Instruction) (accKinds : Array AbiKind)
        (outCode : List Instruction) (outKinds : Array AbiKind),
        pairs.foldlM (fun (acc : List Instruction × Array AbiKind) pair => do
          let expected ← checkedDeclarationParamKind ctx.program target pair.fst
          let (argument, actual) ← compileDeclarationArgument ctx pair.fst pair.snd
          unless actual.leanCompatible expected do
            throw (CompileError.malformed "named-call argument is not Lean-compatible with its parameter ABI")
          return (acc.1 ++ argument, acc.2.push actual)) (accCode, accKinds) =
          .ok (outCode, outKinds) →
        outCode.length = accCode.length + pairs.length := by
      intro pairs; induction pairs with
      | nil =>
          intro accCode accKinds outCode outKinds hF
          simp [pure, Except.pure] at hF; obtain ⟨rfl, rfl⟩ := hF; simp
      | cons pair rest ih =>
          intro accCode accKinds outCode outKinds hF
          rw [List.foldlM_cons] at hF
          obtain ⟨mid, hStep, hRest⟩ := bind_success hF
          obtain ⟨expected, _, hStep⟩ := bind_success hStep
          obtain ⟨⟨argC, actual⟩, hArg, hStep⟩ := bind_success hStep
          by_cases hCompat : actual.leanCompatible expected = true
          · simp only [hCompat, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hStep
            subst mid
            obtain ⟨inst, rfl, _⟩ := compileDeclarationArgument_shape hArg
            have hR := ih (accCode ++ [inst]) (accKinds.push actual) outCode outKinds hRest
            rw [hR, List.length_append, List.length_singleton, List.length_cons]
            omega
          · simp [hCompat, throw, throwThe, MonadExceptOf.throw] at hStep
    have hRes := go (target.params.zip args).toList [] #[] code kinds ok
    simp only [List.length_nil, Nat.zero_add, Array.length_toList, Array.size_zip, hSize,
      Nat.min_self] at hRes
    exact hRes
  · have hNe : (args.size != target.params.size) = true := by simp [hSize]
    simp [hNe, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at ok

/-- Decompose symbolic validation `st.validated` on an external call `let d := fap callee args; tail`,
automatically ruling out `.void` return types and extracting the exact `resultKind`, `ky`,
`resultKind.leanCompatible ky = true`, and continuation validation `flowRest`. -/
private theorem checkInstructions_externalCall_let_labels
    {source : Fir.Wasm.Module} {fn : Fir.Wasm.Function}
    {checkLabels : List Fir.Wasm.LabelTarget}
    {ctx : Fir.Wasm.Context} {calleeDecl : Spec.Decl} {args : Array Spec.Arg}
    {callee : Name} {y : FVarId} {argCode restCode : List Instruction}
    {argKinds : Array AbiKind} {flow : Flow} {sig : Signature} {calleeTy : ImpureType}
    (hNodup : ((fn.params.toList ++ fn.locals.toList).map fun r => r.fst.name).Nodup)
    (hArgsComp : compileDeclarationArguments ctx calleeDecl args = .ok (argCode, argKinds))
    (hCallSig : (fnCheckContextWithLabels source fn checkLabels).callSignature? (.declaration callee) =
      some sig)
    (hParamLen : sig.params.size = calleeDecl.params.size)
    (hResKinds : Fir.Wasm.resultKinds calleeDecl.type = .ok sig.results)
    (hCalleeTy : ImpureType.ofExpr? calleeDecl.type = some calleeTy)
    (hOk : checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some [])
      (argCode ++ [.call (.declaration callee), .localSet y] ++ restCode) = .ok flow) :
    ∃ (resultKind ky : AbiKind) (flowRest : Flow),
      sig.results = #[resultKind] ∧
      impureTypeToAbiKind? calleeTy = some resultKind ∧
      findLocalKind? (fn.params.toList ++ fn.locals.toList) y = some ky ∧
      resultKind.leanCompatible ky = true ∧
      checkInstructions (fnCheckContextWithLabels source fn checkLabels) (some []) restCode =
        .ok flowRest ∧
      (∀ l ∈ flowRest.branches, l ∈ flow.branches) := by
  have hArgInsts := compileDeclarationArguments_all_declArgInst hArgsComp
  have hArgLen := compileDeclarationArguments_length hArgsComp
  -- First prove sig.results = #[resultKind] (ruling out #[] via .localSet y)
  have hResSingle : ∃ resultKind, sig.results = #[resultKind] ∧
      impureTypeToAbiKind? calleeTy = some resultKind := by
    unfold Fir.Wasm.resultKinds at hResKinds
    rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? calleeDecl.type calleeTy hCalleeTy] at hResKinds
    cases hImp : impureTypeToAbiKind? calleeTy with
    | some rk =>
        simp only [hImp, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hResKinds
        exact ⟨rk, hResKinds.symm, rfl⟩
    | none =>
        exfalso
        simp only [hImp, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hResKinds
        have hResEmpty : sig.results = #[] := hResKinds.symm
        let cctx := fnCheckContextWithLabels source fn checkLabels
        change checkInstructions cctx (some []) _ = .ok flow at hOk
        have hSplit1 : argCode ++ [.call (.declaration callee), .localSet y] ++ restCode =
            (argCode ++ [.call (.declaration callee)]) ++ ([.localSet y] ++ restCode) := by
          simp [List.append_assoc]
        rw [hSplit1, checkInstructions_append] at hOk
        obtain ⟨fPre, hFPre, hOk⟩ := bind_success hOk
        obtain ⟨fPost, hFPost, _⟩ := bind_success hOk
        rw [checkInstructions_append] at hFPre
        obtain ⟨fA, hFA, hFPre⟩ := bind_success hFPre
        obtain ⟨fC, hFC, hPreEq⟩ := bind_success hFPre
        simp only [pure, Except.pure, Except.ok.injEq] at hPreEq
        obtain ⟨pushed, hPLen, hFallA⟩ := checkInstructions_declArgs_push hArgInsts [] fA hFA
        rw [hFallA, List.nil_append] at hFC
        obtain ⟨f1, f2, h1, h2, rfl⟩ := checkInstructions_cons_ok hFC
        simp only [checkInstructions, pure, Except.pure, Except.ok.injEq] at h2; subst f2
        rw [symbolicValidatorCall, hCallSig] at h1
        cases hPop : popKinds cctx.function.name pushed sig.params.toList with
        | error _ => simp [hPop, Option.mapM, Bind.bind, Except.bind] at h1
        | ok rem =>
            have hRemNil : rem = [] := by
              unfold popKinds at hPop
              have hEqLen : pushed.length = sig.params.size := by omega
              simp only [Array.length_toList, hEqLen, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self,
                List.take_zero] at hPop
              split at hPop
              · simp only [pure, Except.pure, Except.ok.injEq] at hPop; exact hPop.symm
              · simp [throw, throwThe, MonadExceptOf.throw] at hPop
            simp only [hPop, hResEmpty, hRemNil, Array.toList_empty, List.append_nil,
              Option.mapM, Bind.bind, Except.bind, pure, Except.pure, Functor.map, Except.map,
              Except.ok.injEq] at h1
            subst f1
            have hPreFall : fPre.fallthrough = some [] := by rw [← hPreEq]
            rw [hPreFall] at hFPost
            obtain ⟨fS, _, hFS, _, _⟩ := checkInstructions_cons_ok hFPost
            rw [symbolicValidatorLocalSet] at hFS
            cases hLk : cctx.localKind? y with
            | none => simp [hLk] at hFS
            | some ky =>
                simp only [hLk] at hFS
                unfold popKinds at hFS
                simp [throw, throwThe, MonadExceptOf.throw, Option.mapM, Bind.bind, Except.bind] at hFS
  obtain ⟨resultKind, hResEq, hAbiEq⟩ := hResSingle
  have hCodeReassoc : argCode ++ [.call (.declaration callee), .localSet y] ++ restCode =
      (argCode ++ [.call (.declaration callee)]) ++ [.localSet y] ++ restCode := by
    simp [List.append_assoc]
  rw [hCodeReassoc] at hOk
  obtain ⟨k, ky, flowRest, hKEq, hFindY, hCompat, hRestOk, hBrSub⟩ :=
    checkInstructions_let_rest_kind_labels (P := fun k => k = resultKind) hNodup (fun s f hValOk => by
      rw [checkInstructions_append] at hValOk
      obtain ⟨fA, hFA, hValOk⟩ := bind_success hValOk
      obtain ⟨fC, hFC, hEqF⟩ := bind_success hValOk
      simp only [pure, Except.pure, Except.ok.injEq] at hEqF
      obtain ⟨pushed, hPLen, hFallA⟩ := checkInstructions_declArgs_push hArgInsts s fA hFA
      rw [hFallA] at hFC
      obtain ⟨hFallC, _⟩ := checkInstructions_call_exact_result_labels hCallSig hResEq hFC
      have hTake : (s ++ pushed).take ((s ++ pushed).length - sig.params.size) = s := by
        have hSub : (s ++ pushed).length - sig.params.size = s.length := by
          simp [List.length_append]; omega
        rw [hSub, List.take_left]
      rw [hTake] at hFallC
      exact ⟨resultKind, by rw [← hEqF]; exact hFallC, rfl⟩) hOk
  subst k
  exact ⟨resultKind, ky, flowRest, hResEq, hAbiEq, hFindY, hCompat, hRestOk, hBrSub⟩

private theorem collectEffectiveLocalKindUpdatesAlts_mem
    {program : Fir.LeanIR.ImpureProgram} {alts : List (LCNF.Alt .impure)}
    {alt : LCNF.Alt .impure} {ups : List (FVarId × AbiKind)}
    (hMem : alt ∈ alts)
    (hOk : collectEffectiveLocalKindUpdatesAlts program alts = .ok ups) :
    ∃ ups', collectEffectiveLocalKindUpdates program alt.getCode = .ok ups' := by
  induction alts generalizing ups with
  | nil => cases hMem
  | cons a rest ih =>
      simp only [collectEffectiveLocalKindUpdatesAlts] at hOk
      obtain ⟨cur, hCur, hOk⟩ := bind_success hOk
      obtain ⟨rUps, hRest, _⟩ := bind_success hOk
      rcases List.mem_cons.mp hMem with rfl | hInRest
      · exact ⟨cur, hCur⟩
      · exact ih hInRest hRest

private theorem collectEffectiveLocalKindUpdates_subcode
    {program : Fir.LeanIR.ImpureProgram} {sub root : Spec.Code}
    (hSub : SubCode sub root)
    (hOk : ∃ ups, collectEffectiveLocalKindUpdates program root = .ok ups) :
    ∃ ups', collectEffectiveLocalKindUpdates program sub = .ok ups' := by
  induction hSub with
  | refl => exact hOk
  | letTail _ ih =>
      obtain ⟨ups, h⟩ := ih hOk
      simp only [collectEffectiveLocalKindUpdates] at h
      obtain ⟨_, _, h⟩ := bind_success h
      obtain ⟨rest, hRest, _⟩ := bind_success h
      exact ⟨rest, hRest⟩
  | incTail _ ih | decTail _ ih | osetTail _ ih | usetTail _ ih
  | ssetTail _ ih | setTagTail _ ih | delTail _ ih =>
      obtain ⟨ups, h⟩ := ih hOk
      exact ⟨ups, by simpa [collectEffectiveLocalKindUpdates] using h⟩
  | casesAlt hMem _ ih =>
      obtain ⟨ups, h⟩ := ih hOk
      simp only [collectEffectiveLocalKindUpdates] at h
      exact collectEffectiveLocalKindUpdatesAlts_mem hMem h
  | jpBody _ ih =>
      obtain ⟨ups, h⟩ := ih hOk
      simp only [collectEffectiveLocalKindUpdates] at h
      obtain ⟨body, hBody, _⟩ := bind_success h
      exact ⟨body, hBody⟩
  | jpCont _ ih =>
      obtain ⟨ups, h⟩ := ih hOk
      simp only [collectEffectiveLocalKindUpdates] at h
      obtain ⟨_, _, h⟩ := bind_success h
      obtain ⟨rest, hRest, _⟩ := bind_success h
      exact ⟨rest, hRest⟩

/-- From `st.lowered`, `st.declCode`, and `st.bodySub`, production lowering checked
`effectiveLetValueKind` on the reached `.let d tail` with `d.value = .fap callee args`:
therefore `letTy ≠ .void`, and if `letTy = .erased` then `calleeTy = .erased`. -/
private theorem extern_let_type_compat_of_lowered
    {program : Fir.LeanIR.ImpureProgram} {caches : Array Name}
    {closureCands : Option (Array Spec.Decl)} {decl : Spec.Decl} {declBody : Spec.Code}
    {fn : Fir.Wasm.Function} {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg}
    {tail : Spec.Code} {calleeDecl : Spec.Decl} {attr : ExternAttrData}
    {letTy calleeTy : ImpureType} {resultKind : AbiKind}
    (hLowered : lowerDeclWithClosureCandidates program caches closureCands decl = .ok (some fn))
    (hDeclCode : decl.value = .code declBody)
    (hSub : SubCode (.let d tail) declBody)
    (hVal : d.value = .fap callee args)
    (hFind : program.findDecl? callee = some calleeDecl)
    (hExtern : calleeDecl.value = .extern attr)
    (hLetTy : ImpureType.ofExpr? d.type = some letTy)
    (hCalleeTy : ImpureType.ofExpr? calleeDecl.type = some calleeTy)
    (hAbiCallee : impureTypeToAbiKind? calleeTy = some resultKind) :
    letTy ≠ .void ∧ (letTy = .erased → calleeTy = .erased) := by
  unfold lowerDeclWithClosureCandidates at hLowered
  rw [hDeclCode] at hLowered
  obtain ⟨_, _, hLowered⟩ := bind_success hLowered
  obtain ⟨_, _, hLowered⟩ := bind_success hLowered
  obtain ⟨_, hRefine, _⟩ := bind_success hLowered
  unfold refineNamedCallLocalKinds at hRefine
  obtain ⟨ups, hCollect, _⟩ := bind_success hRefine
  obtain ⟨upsSub, hSubOk⟩ := collectEffectiveLocalKindUpdates_subcode hSub ⟨ups, hCollect⟩
  simp only [collectEffectiveLocalKindUpdates] at hSubOk
  obtain ⟨effKind, hEff, _⟩ := bind_success hSubOk
  unfold effectiveLetValueKind at hEff
  obtain ⟨declared, hLetKind, hEff⟩ := bind_success hEff
  have hLetAbi : impureTypeToAbiKind? letTy = some declared := by
    unfold letValueKind at hLetKind
    rw [hVal] at hLetKind
    unfold checkedAbiKind Fir.Wasm.abiKind at hLetKind
    rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? d.type letTy hLetTy] at hLetKind
    cases hK : impureTypeToAbiKind? letTy with
    | none => simp [hK, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hLetKind
    | some k =>
        simp only [hK, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hLetKind
        subst k; rfl
  have hNotVoid : letTy ≠ .void := by
    intro hV; subst hV; simp [impureTypeToAbiKind?] at hLetAbi
  have hEffRes : effectiveDeclarationResultKind? calleeDecl = some resultKind := by
    unfold effectiveDeclarationResultKind?
    rw [Fir.Wasm.abiKind?_eq_impureType_ofExpr? calleeDecl.type calleeTy hCalleeTy, hAbiCallee]
    simp only [Bind.bind, Option.bind]
    by_cases hT : resultKind = .tobject
    · subst hT; simp [hExtern]
    · have hBne : (resultKind != .tobject) = true := by
        cases resultKind <;> first | exact False.elim (hT rfl) | rfl
      simp [hBne]
  rw [hVal] at hEff
  simp only [hFind, hEffRes] at hEff
  have hCompat : resultKind.leanCompatible declared = true := by
    by_cases hC : resultKind.leanCompatible declared = true
    · exact hC
    · simp [hC, throw, throwThe, MonadExceptOf.throw] at hEff
  refine ⟨hNotVoid, fun hLetEr => ?_⟩
  subst hLetEr
  have hDeclEr : declared = .erased := by
    simpa [impureTypeToAbiKind?] using hLetAbi.symm
  subst hDeclEr
  have hResEr : resultKind = .erased := by
    cases resultKind <;> first | rfl | cases hCompat
  subst hResEr
  cases calleeTy with
  | erased => rfl
  | scalar s => cases s <;> simp [impureTypeToAbiKind?] at hAbiCallee
  | _ => simp [impureTypeToAbiKind?] at hAbiCallee

/-- Every typed external result either passes `Spec.checkedValue v letTy = .ok v`
unchanged or fails narrowing with `.error .invalid` (never coercing a non-erased
value into `.erased`). -/
private theorem checkedValue_let_eq_or_fault {v : Spec.Value .bits32}
    {calleeTy letTy : ImpureType}
    (hMatch : v.matchesType calleeTy = true)
    (hNotVoid : letTy ≠ .void)
    (hErased : letTy = .erased → calleeTy = .erased) :
    Spec.checkedValue v letTy = .ok v ∨ Spec.checkedValue v letTy = .error .invalid := by
  by_cases hLetEr : letTy = .erased
  · subst hLetEr
    have hCTyEr := hErased rfl
    subst hCTyEr
    have hVEr : v = .erased := by
      cases v with
      | erased => rfl
      | scalar s => cases s <;> cases hMatch
      | object ref => cases ref <;> cases hMatch
    subst hVEr
    left
    simp [Spec.checkedValue, Spec.ensure, Spec.Value.loc?, Spec.Value.matchesType,
      ImpureType.isObjectField, Bind.bind, Except.bind, pure, Except.pure]; rfl
  · have hCond : (letTy == .erased || letTy == .void) = false := by
      cases letTy <;> first | exact False.elim (hLetEr rfl) | exact False.elim (hNotVoid rfl) | rfl
    cases hM : v.matchesType letTy with
    | true =>
        left
        simp [Spec.checkedValue, hCond, hM, Spec.ensure, Bind.bind, Except.bind, pure, Except.pure]
    | false =>
        right
        simp [Spec.checkedValue, hCond, hM, Spec.ensure, Bind.bind, Except.bind]

/-! ## `LiveMappedHeapRel` Boundary Adapter (`restrictAddrMapToLive` + `mergeDead`) -/

/-- Merge a post-call live address map back over an older address map so that
every pre-call dead location keeps its old address while every post-call live
location takes its new address. -/
def mergeDead (old liveNew : AddrMap) : AddrMap :=
  fun l => match liveNew l with
    | some a => some a
    | none => old l

private theorem mergeDead_extends_right (old liveNew : AddrMap) :
    liveNew.Extends (mergeDead old liveNew) := by
  intro l a h
  simp [mergeDead, h]

private theorem requestRoots_contains_arg_loc {caller : Spec.Roots} {q : Spec.Request .bits32}
    (hLen : q.params.size = q.args.size)
    {v : Spec.Value .bits32} (hv : v ∈ q.args) {loc : Spec.Location}
    (hPt : Spec.pointsTo v loc) :
    loc ∈ (Spec.requestRoots caller q).owned ++ (Spec.requestRoots caller q).borrowed := by
  unfold Spec.requestRoots
  rw [← Array.foldl_toList]
  have hAddKeep : ∀ (r : Spec.Roots) (u : Spec.Value .bits32) (b : Bool) (x : Spec.Location),
      x ∈ r.owned ++ r.borrowed → x ∈ (r.add u b).owned ++ (r.add u b).borrowed := by
    intro r u b x hx
    unfold Spec.Roots.add
    cases u.loc? with
    | none => exact hx
    | some l' =>
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true, List.mem_append, List.mem_cons] at hx ⊢
        · rcases hx with h1 | h2
          · exact .inl (.inr h1)
          · exact .inr h2
        · rcases hx with h1 | h2
          · exact .inl h1
          · exact .inr (.inr h2)
  have hAddSelf : ∀ (r : Spec.Roots) (u : Spec.Value .bits32) (b : Bool) (l : Spec.Location),
      u.loc? = some l → l ∈ (r.add u b).owned ++ (r.add u b).borrowed := by
    intro r u b l hl
    unfold Spec.Roots.add; rw [hl]
    cases b <;> simp
  have hFold : ∀ (ps : List (Spec.Param × Spec.Value .bits32)) (r : Spec.Roots),
      (loc ∈ r.owned ++ r.borrowed ∨ ∃ p u, (p, u) ∈ ps ∧ u.loc? = some loc) →
      loc ∈ (ps.foldl (fun acc pv => acc.add pv.2 pv.1.borrow) r).owned ++
        (ps.foldl (fun acc pv => acc.add pv.2 pv.1.borrow) r).borrowed := by
    intro ps; induction ps with
    | nil =>
        intro r hOr
        rcases hOr with h | ⟨_, _, hm, _⟩
        · exact h
        · cases hm
    | cons pv rest ih =>
        intro r hOr
        rcases pv with ⟨p0, v0⟩
        rw [List.foldl_cons]
        apply ih
        rcases hOr with h | ⟨p, u, hm, hu⟩
        · exact .inl (hAddKeep r v0 p0.borrow loc h)
        · rcases List.mem_cons.mp hm with hEq | hTail
          · cases hEq; exact .inl (hAddSelf r v0 p0.borrow loc hu)
          · exact .inr ⟨p, u, hTail, hu⟩
  apply hFold
  right
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hv
  have hiP : i < q.params.size := by omega
  have hMemZip : (q.params[i], q.args[i]) ∈ (q.params.zip q.args).toList := by
    rw [Array.mem_toList_iff, Array.mem_iff_getElem]
    exact ⟨i, by simp [Array.size_zip, hi, hiP], by simp [Array.getElem_zip]⟩
  exact ⟨q.params[i], q.args[i], hMemZip, hPt⟩

private theorem reachable_live_of_fields
    {mod : Spec.Module} {rt : Spec.Runtime .bits32} {caller : Spec.Roots}
    {q : Spec.Request .bits32} {slots : Spec.OpenSlots}
    (hLen : q.params.size = q.args.size)
    (owns : Spec.Ownership mod rt (Spec.requestRoots caller q) slots)
    (fields : LiveFields rt.heap)
    {l : Spec.Location} (hReach : Spec.Reachable rt.heap q.args l) :
    Spec.LiveAt rt.heap l := by
  cases hReach with
  | root hv hPt =>
      exact owns.rootsLive _ (requestRoots_contains_arg_loc hLen hv hPt)
  | field _ hAt hLive hField hPt =>
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hField
      exact fields hAt hLive (Array.getElem?_eq_getElem hi) hPt

private theorem liveMapped_post_merge
    {tables : ClosureTables} {mod : Spec.Module} {rt : Spec.Runtime .bits32}
    {caller : Spec.Roots} {q : Spec.Request .bits32}
    {h' : Spec.Heap .bits32} {w' : Nat} {report : Option String}
    {v : Spec.Value .bits32} {c : ConcreteValue}
    {memOld memNew : MemoryState} {am amLive' : AddrMap}
    (hLen : q.params.size = q.args.size)
    {slots : Spec.OpenSlots}
    (owns : Spec.Ownership mod rt (Spec.requestRoots caller q) slots)
    (fields : LiveFields rt.heap)
    (post : Spec.LeafPost mod rt caller q slots v h' w' report)
    (hHeapOld : HeapRel tables rt.heap memOld am)
    (hExtLive : (restrictAddrMapToLive rt.heap am).Extends amLive')
    (hHeapNew : LiveMappedHeapRel tables h' memNew amLive')
    (hValLive : SpecValueRel amLive' c v) :
    let am' := mergeDead am amLive'
    am.Extends am' ∧
    HeapRel tables h' memNew am' ∧
    SpecValueRel am' c v := by
  dsimp only
  have hRight : amLive'.Extends (mergeDead am amLive') := mergeDead_extends_right am amLive'
  have hOldExt : am.Extends (mergeDead am amLive') := by
    intro l a hOld
    by_cases hLive : Spec.LiveAt rt.heap l
    · have hInLive : restrictAddrMapToLive rt.heap am l = some a := by
        rw [restrictAddrMapToLive_preserves hLive]; exact hOld
      have hInNew := hExtLive l a hInLive
      simp [mergeDead, hInNew]
    · have hLt : l < rt.heap.size := hHeapOld.domainBound l a hOld
      have hNotReach : ¬ Spec.Reachable rt.heap q.args l :=
        fun hR => hLive (reachable_live_of_fields hLen owns fields hR)
      have hFrame := post.frame l hLt hNotReach
      have hNotLiveNew : ¬ Spec.LiveAt h' l := by
        rintro ⟨cell, hAtCell, hAlive⟩
        rw [hFrame] at hAtCell
        exact hLive ⟨cell, hAtCell, hAlive⟩
      have hNewNone : amLive' l = none := by
        cases hL : amLive' l with
        | none => rfl
        | some a' => exact False.elim (hNotLiveNew (hHeapNew.2 l a' hL))
      simp [mergeDead, hNewNone, hOld]
  refine ⟨hOldExt, ?_, hValLive.mono hRight⟩
  refine ⟨hHeapNew.1.frontier, hHeapNew.1.cursorPos, ?_, ?_, ?_⟩
  · intro l a hM
    unfold mergeDead at hM
    cases hL : amLive' l with
    | some a' =>
        rw [hL] at hM; cases hM
        exact hHeapNew.1.domainBound l a hL
    | none =>
        rw [hL] at hM
        exact Nat.lt_of_lt_of_le (hHeapOld.domainBound l a hM) post.monotone
  · intro l cell hAt hAlive
    obtain ⟨addr, hMap, hIsHeap, hCell⟩ := hHeapNew.1.live l cell hAt hAlive
    exact ⟨addr, hRight l addr hMap, hIsHeap,
      hCell.of_bytes_eq hRight (Nat.le_refl _) (Nat.le_refl _) (fun _ _ _ _ _ => rfl)⟩
  · intro l₁ l₂ c₁ c₂ a₁ a₂ h₁ h₂ hNe hAt1 hLive1 hAt2 hLive2 hM1 hM2 hR1 hR2
    obtain ⟨addr1, hMap1, _, _⟩ := hHeapNew.1.live l₁ c₁ hAt1 hLive1
    obtain ⟨addr2, hMap2, _, _⟩ := hHeapNew.1.live l₂ c₂ hAt2 hLive2
    have hEq1 : a₁ = addr1 := Option.some.inj (hM1.symm.trans (hRight l₁ addr1 hMap1))
    have hEq2 : a₂ = addr2 := Option.some.inj (hM2.symm.trans (hRight l₂ addr2 hMap2))
    rw [hEq1] at hR1 ⊢
    rw [hEq2] at hR2 ⊢
    exact hHeapNew.1.disjoint l₁ l₂ c₁ c₂ addr1 addr2 h₁ h₂ hNe hAt1 hLive1 hAt2 hLive2
      hMap1 hMap2 hR1 hR2

private theorem resolvedExternalImportAt_in {reuse : FirTalos.Concrete.Hosting}
    {source : Fir.Wasm.Module} {spell : Name → String} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {index : Nat} {sourceImport : Fir.Wasm.Import} {declaration : Name}
    {types : ExternalTypes} {resultKind : AbiKind}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind]) :
    target.wasmModule.imports[index]? = some (importDecl sourceImport) ∧
      hosts.env.funcs[index]? = some
        (externalFn (externalOperationOfImport declaration types sourceImport) resultKind) := by
  obtain ⟨types', resultKindOpt, host, metadata', result', _, hostAt, function⟩ :=
    FirTalos.Concrete.resolveHostsIn_external_at resolved found external
  have typesEq : types' = types := Option.some.inj (metadata'.symm.trans metadata)
  have resultKindEq : resultKindOpt = some resultKind := by
    have rows := result'.symm.trans result
    cases hopt : resultKindOpt with
    | none => simp [hopt] at rows
    | some k =>
        have kEq : k = resultKind := by simpa [hopt] using rows
        subst k; rfl
  have importLayout : target.wasmModule.imports =
      source.imports.toList.map importDecl := by
    obtain ⟨_, _, layout⟩ := adapt_preserves_module_layout adapted
    rw [layout]
  refine ⟨?_, ?_⟩
  · rw [importLayout, List.getElem?_map, Array.getElem?_toList, found]
    rfl
  · simp [FirTalos.Concrete.ResolvedHosts.env, hostAt, function, typesEq,
      resultKindEq, externalOperationOfImport]

private theorem externalImport_oracle_error_atTime_in {reuse : FirTalos.Concrete.Hosting}
    {source : Fir.Wasm.Module} {spell : Name → String} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {index : Nat} {sourceImport : Fir.Wasm.Import} {declaration : Name}
    {types : ExternalTypes} {resultKind : AbiKind}
    {start : StructuredWasmState Host} {time : Nat}
    {store : Wasm.Store Host} {locals : Wasm.Locals}
    {physicalArgs below : List Wasm.Value} {concreteArgs : List LaneValue}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (found : source.imports[index]? = some sourceImport)
    (external : sourceImport.key = .external declaration)
    (metadata : sourceImport.externalTypes? = some types)
    (result : sourceImport.signature.results = #[resultKind])
    (arity : (importDecl sourceImport).params.length = physicalArgs.length)
    (stack : locals.values = physicalArgs.reverse ++ below)
    (decoded : decodePhysicalLanes 0 sourceImport.signature.params.toList physicalArgs =
      .ok concreteArgs)
    (failure : ConcreteError)
    (called : store.host.externals.call
      (concreteExternalRequest (externalOperationOfImport declaration types sourceImport)
        resultKind concreteArgs.toArray) store.host.runtime = .error failure)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time =
      .inr ⟨store, .running locals (.call index :: rest), frames⟩) :
    ∃ failedStore,
      failedStore = externalTrapStore store failure.toTrap ∧
      atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 1) =
        .inl (classifyHeapTrap (viewEvents id) trap time failedStore) ∧
      failedStore.host.failure? = some (.runtime failure.toTrap) ∧
      failedStore.host.runtime = store.host.runtime := by
  obtain ⟨imported, selected⟩ := resolvedExternalImportAt_in adapted resolved found
    external metadata result
  let operation := externalOperationOfImport declaration types sourceImport
  let trapStore := externalTrapStore store failure.toTrap
  have failed := externalImport_execOne_error_exact target.wasmModule hosts.env index
      (importDecl sourceImport) operation resultKind store locals physicalArgs below
      concreteArgs failure imported selected arity stack decoded called
  refine ⟨trapStore, rfl, ?_, rfl, rfl⟩
  rw [atTime_succ, reached]
  simp only [returnMachine, targetStepWithTerminal, imported, failed]
  rfl

private theorem liveMapped_restrict_args_in {reuse : FirTalos.Concrete.Hosting}
    {tables : ClosureTables} {mod : Spec.Module} {rt : Spec.Runtime .bits32}
    {caller : Spec.Roots} {q : Spec.Request .bits32}
    {mem : MemoryState} {am : AddrMap} {cs : Array ConcreteValue}
    (hLen : q.params.size = q.args.size)
    {slots : Spec.OpenSlots}
    (owns : Spec.Ownership mod rt (Spec.requestRoots caller q) slots)
    (fields : LiveFields rt.heap)
    (hHeap : MemRel reuse tables rt.heap mem am)
    (hArgs : TraceRel (SpecValueRel am) cs q.args) :
    hostHeapRel reuse tables rt.heap mem (restrictAddrMapToLive rt.heap am) ∧
    TraceRel (SpecValueRel (restrictAddrMapToLive rt.heap am)) cs q.args := by
  refine ⟨MemRel.restrictAtLiveFields fields hHeap, hArgs.1, fun i h1 h2 => ?_⟩
  apply SpecValueRel.restrictAtLive (hArgs.2 i h1 h2)
  intro loc hPt
  exact owns.rootsLive _ (requestRoots_contains_arg_loc hLen (Array.getElem_mem h2) hPt)

private theorem liveMapped_post_merge_in {reuse : FirTalos.Concrete.Hosting}
    {tables : ClosureTables} {mod : Spec.Module} {rt : Spec.Runtime .bits32}
    {caller : Spec.Roots} {q : Spec.Request .bits32}
    {h' : Spec.Heap .bits32} {w' : Nat} {report : Option String}
    {v : Spec.Value .bits32} {c : ConcreteValue}
    {memOld memNew : MemoryState} {am amLive' : AddrMap}
    (hLen : q.params.size = q.args.size)
    {slots : Spec.OpenSlots}
    (owns : Spec.Ownership mod rt (Spec.requestRoots caller q) slots)
    (fields : LiveFields rt.heap)
    (post : Spec.LeafPost mod rt caller q slots v h' w' report)
    (hHeapOld : MemRel reuse tables rt.heap memOld am)
    (hExtLive : (restrictAddrMapToLive rt.heap am).Extends amLive')
    (hHeapNew : hostHeapRel reuse tables h' memNew amLive')
    (hValLive : SpecValueRel amLive' c v) :
    let am' := mergeDead am amLive'
    am.Extends am' ∧
    MemRel reuse tables h' memNew am' ∧
    SpecValueRel am' c v := by
  obtain ⟨hExt, hHeap', hVal'⟩ :=
    liveMapped_post_merge hLen owns fields post hHeapOld.heap hExtLive hHeapNew.live hValLive
  refine ⟨hExt, ?_, hVal'⟩
  cases reuse with
  | frontier => exact hHeap'
  | lists _ =>
      refine ⟨hHeap', hHeapNew.2.fits, hHeapNew.2.apart, ?_⟩
      intro b hb l cell a hdr hAt hLive hMap hRead
      obtain ⟨addrLive, hMapLive, _, _⟩ := hHeapNew.1.1.live l cell hAt hLive
      have hEqA : a = addrLive :=
        Option.some.inj (hMap.symm.trans (mergeDead_extends_right am amLive' l addrLive hMapLive))
      subst hEqA
      exact hHeapNew.2.live b hb l cell a hdr hAt hLive hMapLive hRead

/-! ## Minimal Service Bridge Premises (`HostedExternalCallContext`) -/

/-- Service contract for ordinary (non-`panicCore`) external imports.
Unlike global equality `services.externals tgt = externalImplOfOracle tgt`, this
contract:
1. Coexists cleanly with `PanicCoreReporterLaw` in the same `HostServices` (only
   constraining declarations with `Spec.isPanicCore declName attr = false`),
2. Preserves the kind, operation, request, and available capacity on every
   exhausted reply, with the step supplied by the target interpreter.
3. Captures `ExternalOracleObservationAt` on the `.ok` branch for BOTH visible
   public/report calls and silent private primitives. -/
structure OrdinaryExternalServiceLaw (services : HostServices) (mod : Spec.Module)
    (tgt : TargetOracle) : Prop where
  ok : ∀ (decl : Spec.Decl) (attr : ExternAttrData) (req : ConcreteExternalRequest)
      (runtime : ConcreteRuntimeState) (value : ConcreteValue) (heap : MemoryState)
      (world : Nat) (obs : Option Observed),
      mod.program.findDecl? req.name = some decl →
      decl.value = .extern attr →
      Spec.isPanicCore req.name attr = false →
      req.isPanicCore = false →
      tgt req.name (req.args.map ConcreteValue.ofLaneValue) runtime.heap runtime.world =
        .ok value heap world obs →
      (services.externals tgt).call req runtime =
        .ok { value := value.toLaneValue, heap, world } ∧
      services.observe tgt (req.event runtime.heap runtime.world value.toLaneValue world) = obs
  refuse : ∀ (decl : Spec.Decl) (attr : ExternAttrData) (req : ConcreteExternalRequest)
      (runtime : ConcreteRuntimeState) (reason : String),
      mod.program.findDecl? req.name = some decl →
      decl.value = .extern attr →
      Spec.isPanicCore req.name attr = false →
      req.isPanicCore = false →
      tgt req.name (req.args.map ConcreteValue.ofLaneValue) runtime.heap runtime.world =
        .refuse reason →
      ∃ err : ConcreteError,
        (services.externals tgt).call req runtime = .error err ∧
        ∀ (stepIdx : Nat) (store : Wasm.Store Host),
          store.host.runtime = runtime →
          store.host.failure? = some (.runtime err.toTrap) →
          classifyHeapTrap (viewEvents id) (services.trap tgt) stepIdx store =
            .definedFail runtime.trace runtime.world (.externalRefusal req.name reason)
  panic : ∀ (decl : Spec.Decl) (attr : ExternAttrData) (req : ConcreteExternalRequest)
      (runtime : ConcreteRuntimeState) (message : String),
      mod.program.findDecl? req.name = some decl →
      decl.value = .extern attr →
      Spec.isPanicCore req.name attr = false →
      req.isPanicCore = false →
      tgt req.name (req.args.map ConcreteValue.ofLaneValue) runtime.heap runtime.world =
        .panic message →
      ∃ err : ConcreteError,
        (services.externals tgt).call req runtime = .error err ∧
        ∀ (stepIdx : Nat) (store : Wasm.Store Host),
          store.host.runtime = runtime →
          store.host.failure? = some (.runtime err.toTrap) →
          classifyHeapTrap (viewEvents id) (services.trap tgt) stepIdx store =
            .definedFail runtime.trace runtime.world (.panic message)
  exhausted : ∀ (decl : Spec.Decl) (attr : ExternAttrData) (req : ConcreteExternalRequest)
      (runtime : ConcreteRuntimeState) (witness : ExhaustionWitness),
      mod.program.findDecl? req.name = some decl →
      decl.value = .extern attr →
      Spec.isPanicCore req.name attr = false →
      req.isPanicCore = false →
      tgt req.name (req.args.map ConcreteValue.ofLaneValue) runtime.heap runtime.world =
        .exhausted witness →
      ∃ err : ConcreteError,
        (services.externals tgt).call req runtime = .error err ∧
        ∀ (stepIdx : Nat) (store : Wasm.Store Host),
          store.host.runtime = runtime →
          store.host.failure? = some (.runtime err.toTrap) →
          classifyHeapTrap (viewEvents id) (services.trap tgt) stepIdx store =
            .exhausted runtime.trace runtime.world { witness with stepIndex := stepIdx }

/-- Uniform service contract for `panicCore` declarations (`Spec.isPanicCore req.name attr = true`),
polymorphic over `{reuse : FirTalos.Concrete.Hosting}` (`MemRel reuse tables`).
Generalized beyond `HostedPanicAdvance.PanicCoreServiceLaw`:
1. Supports any declaration with `Spec.isPanicCore name attr = true` (including
   `@[extern "lean_panic_fn_borrowed"]`),
2. Works directly under `WithinBudget` (requiring only `mem.heapCursor ≤ runtime.heap.heapCursor`
   or `WithinCharge mem nextHeap`, so prior external calls with `traceBytes > 0` are preserved!),
3. Preserves `MemRel reuse tables` (including `Blocks mem.released` when `reuse = .lists _`). -/
structure PanicCoreReporterLaw (services : HostServices) (mod : Spec.Module)
    (tables : ClosureTables) (tgt : TargetOracle) (reuse : FirTalos.Concrete.Hosting := .frontier) : Prop where
  reportCall : ∀ (decl : Spec.Decl) (attr : ExternAttrData) (req : ConcreteExternalRequest)
      (runtime : ConcreteRuntimeState) (am : AddrMap)
      (sourceHeap retainedHeap nextHeap : Spec.Heap .bits32)
      (v msg : Spec.Value .bits32) (defaultArg : ConcreteValue) (ptr : Word32) (message : String),
      mod.program.findDecl? req.name = some decl →
      decl.value = .extern attr →
      Spec.isPanicCore req.name attr = true →
      req.isPanicCore = true →
      req.args = #[.word32 Word32.zero, defaultArg.toLaneValue, .word32 ptr] →
      readStringPayload runtime.heap ptr = .ok (stringUtf8Bytes message) →
      MemRel reuse tables sourceHeap runtime.heap am →
      SpecValueRel am defaultArg v →
      SpecValueRel am (.word32 ptr) msg →
      Spec.retains sourceHeap v = .ok retainedHeap →
      Spec.release retainedHeap msg = .ok nextHeap →
      (∃ mem am',
        (services.externals tgt).call req runtime =
          .ok { value := defaultArg.toLaneValue, heap := mem, world := runtime.world } ∧
        am.Extends am' ∧
        MemRel reuse tables nextHeap mem am' ∧
        (mem.heapCursor ≤ runtime.heap.heapCursor ∨ WithinCharge mem nextHeap)) ∧
      services.observe tgt (req.event runtime.heap runtime.world defaultArg.toLaneValue runtime.world) =
        some (.report message)

/-- Every field of a live cell must have a live target at a reached host
request. Open slots whose previous contents are still live are allowed.
The checker already ensures this for the argument graph. -/
def ExternalFieldsLive (mod : Spec.Module) (entry : Name)
    (oracle : Spec.ExternalOracle .bits32) (input : SourceInput) : Prop :=
  ∀ (n : Nat) (q : Spec.Request .bits32) fr rt,
    Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.call q.name q.args, fr, rt⟩ →
    Spec.HostRule mod q → LiveFields rt.heap

/-- Only the condition on live fields is additional to the service laws,
entry data, host agreement and the compiled import map. -/
structure HostedExternalCallContext
    (mod : Spec.Module) (entry : Name) (art : HostedArtifact)
    (tables : ClosureTables) (hosts : FirTalos.Concrete.ResolvedHosts)
    (services : HostServices) (oracle : Spec.ExternalOracle .bits32) (tgt : TargetOracle)
    (caches : Array Name) (closureCands : Option (Array Spec.Decl))
    (CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop)
    (budgetGuard : Prop)
    (input : SourceInput) (init : TargetInit) (am0 : AddrMap)
    (initial : StructuredWasmState Host) (reuse : FirTalos.Concrete.Hosting := .frontier) : Prop where
  /-- Every `.extern` declaration in `mod.program` is present in `art.symbolic.imports`.
      Discharged unconditionally for compiled artifacts by `ExternalImportMap.of_compiled`. -/
  externalImports : ExternalImportMap mod art
  /-- Initial target store uses `services.externals tgt`.
      Discharged unconditionally for `entryFrame (initializeInstance ...)` by `initializeInstance_externals`. -/
  initialExternals : initial.store.host.externals = services.externals tgt
  /-- Entry argument typing (`LegalInput.args`), used with `checked_representation` and
      `named_erased_argument` to discharge erased parameter agreement unconditionally. -/
  entryArgs : Spec.EntryArgs mod entry input.args input.base
  /-- Initial ownership (`LegalInput.owned`), used with `checked_representation` and
      `named_erased_argument` to discharge erased parameter agreement unconditionally. -/
  initialOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base
  /-- Contract oracle refinement relation on `hostHeapRel reuse tables`. -/
  oracleRel : OracleRel mod (hostHeapRel reuse tables) oracle tgt
  /-- Extracts `Frugal` from `budgetGuard` (identity `id` in `general_meetsContract`). -/
  frugalOfGuard : budgetGuard → Frugal mod (hostHeapRel reuse tables) oracle tgt
  /-- Host service implementation & observer/trap classification for ordinary external calls. -/
  ordinaryService : OrdinaryExternalServiceLaw services mod tgt
  fields : ExternalFieldsLive mod entry oracle input

private theorem noFail_bindParams (ps : Array Spec.Param) (vs : Array (Spec.Value .bits32)) :
    NoFail (Spec.bindParams [] ps vs) := by
  intro why eq
  cases hEqSz : (ps.size == vs.size) with
  | false => unfold Spec.bindParams at eq; simp [hEqSz, Spec.ensure, Bind.bind, Except.bind] at eq
  | true =>
      have hSz : ps.size = vs.size := beq_iff_eq.mp hEqSz
      rw [bind_eq [] hSz] at eq
      have go : ∀ (qs : List Spec.Param) (ws : List (Spec.Value .bits32)) (acc : Spec.Env .bits32),
          NoFail (bindList acc qs ws) := by
        intro qs; induction qs with
        | nil => intro ws acc; cases ws with | nil => exact noFail_pure _ | cons _ _ => intro _ h; cases h
        | cons q qs' ih =>
            intro ws acc; cases ws with
            | nil => intro _ h; cases h
            | cons w ws' =>
                simp only [bindList]
                exact noFail_bind (noFail_need _) fun _ =>
                  noFail_bind (noFail_checkedValue _ _) fun _ => ih ws' _
      exact go ps.toList vs.toList [] why eq

private theorem noFail_observeAt : ∀ (depth : Nat) (h : Spec.Heap .bits32) (v : Spec.Value .bits32),
    NoFail (Spec.observeAt depth h v)
  | _, _, .erased => fun _ h => by simp [Spec.observeAt] at h
  | _, _, .scalar _ => fun _ h => by simp [Spec.observeAt] at h
  | _, _, .object (.tagged _ _) => fun _ h => by simp [Spec.observeAt] at h
  | 0, _, .object (.heap _) => fun _ h => by simp [Spec.observeAt] at h
  | depth + 1, h, .object (.heap l) => by
      simp only [Spec.observeAt]
      refine noFail_bind (noFail_live _ _) fun cell => ?_
      cases cell.object with
      | ctor c =>
          have hMap : NoFail (c.objectFields.toList.mapM (Spec.observeAt depth h)) := by
            have go : ∀ (xs : List (Spec.Value .bits32)),
                NoFail (xs.mapM (Spec.observeAt depth h)) := by
              intro xs; induction xs with
              | nil => exact noFail_pure _
              | cons u us ih =>
                  rw [List.mapM_cons]
                  exact noFail_bind (noFail_observeAt depth h u) fun _ =>
                    noFail_bind ih fun _ => noFail_pure _
            exact go c.objectFields.toList
          exact noFail_bind hMap fun _ => noFail_pure _
      | array xs =>
          have go : ∀ (ys : List (Spec.Value .bits32)),
              NoFail (ys.mapM (Spec.observeAt depth h)) := by
            intro ys; induction ys with
            | nil => exact noFail_pure _
            | cons u us ih =>
                rw [List.mapM_cons]
                exact noFail_bind (noFail_observeAt depth h u) fun _ =>
                  noFail_bind ih fun _ => noFail_pure _
          exact noFail_bind (go xs.toList) fun _ => noFail_pure _
      | boxed _ => exact noFail_pure _
      | closure _ _ _ => exact noFail_pure _
      | string _ => exact noFail_pure _
      | natural _ => exact noFail_pure _
      | integer _ => exact noFail_pure _
      | byteArray _ => exact noFail_pure _
      | «opaque» _ => exact noFail_pure _

private theorem noFail_observe (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.observe h v) := noFail_observeAt h.size h v

private theorem noFail_retains (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.retains h v) := by
  unfold Spec.retains
  refine noFail_bind (noFail_ensure _ _) fun _ => ?_
  cases v with
  | scalar _ => intro _ h; cases h
  | erased => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
  | object ref =>
      cases ref with
      | tagged _ _ => exact noFail_bind (noFail_ensure _ _) fun _ => noFail_pure _
      | heap _ => exact noFail_bind (noFail_live _ _) fun _ => noFail_pure _

private theorem noFail_release (h : Spec.Heap .bits32) (v : Spec.Value .bits32) :
    NoFail (Spec.release h v) := by
  unfold Spec.release
  simpa using noFail_releaseAt h.size h v

private theorem noFail_reportPanic (req : Spec.Request .bits32) (rt : Spec.Runtime .bits32) :
    NoFail (Spec.reportPanic req rt) := by
  unfold Spec.reportPanic
  cases req.args.toList with
  | nil => intro _ h; cases h
  | cons a0 r0 =>
      cases a0 with
      | erased =>
          cases r0 with
          | nil => intro _ h; cases h
          | cons a1 r1 =>
              cases r1 with
              | nil => intro _ h; cases h
              | cons a2 r2 =>
                  cases r2 with
                  | cons _ _ => intro _ h; cases h
                  | nil =>
                      cases req.params.toList with
                      | nil => intro _ h; cases h
                      | cons p0 pr0 =>
                          cases pr0 with
                          | nil => intro _ h; cases h
                          | cons p1 pr1 =>
                              cases pr1 with
                              | nil => intro _ h; cases h
                              | cons p2 pr2 =>
                                  cases pr2 with
                                  | cons _ _ => intro _ h; cases h
                                  | nil =>
                                      refine noFail_bind (noFail_ensure _ _) fun _ =>
                                        noFail_bind (noFail_need _) fun loc =>
                                        noFail_bind (noFail_live _ _) fun cell => ?_
                                      cases cell.object with
                                      | string _ =>
                                          exact noFail_bind (noFail_retains _ _) fun h1 =>
                                            noFail_bind (noFail_release _ _) fun _ => noFail_pure _
                                      | _ => intro _ h; cases h
      | _ => intro _ h; cases h

private theorem observe_string_of_live {h : Spec.Heap .bits32} {msg : Spec.Value .bits32}
    {loc : Spec.Location} {cell : Spec.HeapCell .bits32} {s : String}
    (hLoc : msg.loc? = some loc) (hLive : Spec.live h loc = .ok cell)
    (hStr : cell.object = .string s) :
    Spec.observe h msg = .ok (.string s) := by
  have hMsgEq : msg = .object (.heap loc) := by
    cases msg with
    | erased => simp [Spec.Value.loc?] at hLoc
    | scalar _ => simp [Spec.Value.loc?] at hLoc
    | object ref =>
        cases ref with
        | tagged _ _ => simp [Spec.Value.loc?] at hLoc
        | heap l => simp [Spec.Value.loc?] at hLoc; subst hLoc; rfl
  subst hMsgEq
  obtain ⟨hAt, _⟩ := spec_live_iff.mp hLive
  have hPos : 0 < h.size := by
    by_contra hZero
    have hZ : h.size = 0 := by omega
    rw [Array.getElem?_eq_none (by omega)] at hAt; cases hAt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hPos)
  unfold Spec.observe
  rw [hk]
  simp [Spec.observeAt, hLive, hStr, Bind.bind, Except.bind, pure, Except.pure]

private theorem external_preInvoke_or_fault
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg}
    {tail : Spec.Code} {calleeDecl : Spec.Decl} {attr : ExternAttrData}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (atCall : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩)
    (hValue : d.value = .fap callee args)
    (hNonempty : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hExtern : calleeDecl.value = .extern attr) :
    (∃ letTy rawVals calleeEnv calleeTy extArgs,
      ImpureType.ofExpr? d.type = some letTy ∧
      args.mapM sc.arg = .ok rawVals ∧
      rawVals.isEmpty = false ∧
      Spec.bindParams [] calleeDecl.params rawVals = .ok calleeEnv ∧
      ImpureType.ofExpr? calleeDecl.type = some calleeTy ∧
      (mod.metaOf callee).initClass = .regular ∧
      calleeDecl.params.mapM (fun p => Spec.need (calleeEnv.lookup p.fvarId)) = .ok extArgs ∧
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) =
        .inr ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ ∧
      (∀ (extRes : Spec.Exec (Spec.Runtime .bits32 × Spec.Value .bits32)),
        Spec.external oracle
          ⟨callee, calleeDecl.params, calleeTy, extArgs, (mod.metaOf callee).publicIO,
            attr, (mod.metaOf callee).resultMode⟩ rt = extRes →
        match extRes with
        | .error .invalid =>
            Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ =
              .inl (.goesWrong rt.trace)
        | .error (.failure why) =>
            Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ =
              .inl (.definedFail rt.trace rt.world why)
        | .ok (rt', v) =>
            Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
              ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ =
              .inr ⟨.ret v (mod.metaOf callee).resultMode,
                .bind sc d.fvarId letTy tail :: sFrames, rt'⟩)) ∨
    (∃ faultN, Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) faultN = .inl (.goesWrong rt.trace)) := by
  have hProg1 : (∃ mid, Spec.step mod (Spec.stickyRcPolicy .bits32) oracle
      ⟨.code sc (.let d tail), sFrames, rt⟩ = .inr mid) ∨
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) = .inl (.goesWrong rt.trace) := by
    apply progress_of_runCode_or_fault atCall
    dsimp only [Spec.runCode]; unfold Spec.evalLet; rw [hValue]
    exact noFail_bind (noFail_need _) fun _ =>
      noFail_bind (noFail_arrayMapM (noFail_scopeArg sc) args) fun _ => noFail_pure _
  rcases hProg1 with ⟨mid, hStep1⟩ | hFault1
  · have hRun1 : Spec.evalLet mod (Spec.stickyRcPolicy .bits32)
        ⟨.code sc (.let d tail), sFrames, rt⟩ sc d tail = .ok mid := by
      unfold Spec.step Spec.advance at hStep1; simp only [Spec.runCode] at hStep1
      cases hE : Spec.evalLet mod (Spec.stickyRcPolicy .bits32)
          ⟨.code sc (.let d tail), sFrames, rt⟩ sc d tail with
      | error e => rw [hE] at hStep1; cases e <;> simp [bind, Except.bind] at hStep1
      | ok m => rw [hE] at hStep1; simp [bind, Except.bind, pure, Except.pure] at hStep1; subst m; rfl
    unfold Spec.evalLet at hRun1; rw [hValue] at hRun1
    obtain ⟨letTy, hLetNeed, hRun1⟩ := bind_success hRun1
    have hLetTy : ImpureType.ofExpr? d.type = some letTy := by
      unfold Spec.need at hLetNeed; split at hLetNeed <;> cases hLetNeed; assumption
    obtain ⟨rawVals, hRaw, hMidEq⟩ := bind_success hRun1
    simp only [pure, Except.pure, Except.ok.injEq] at hMidEq; subst mid
    have hAt1 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) (n + 1) =
        .inr ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ := by
      rw [Spec.atTime, atCall]; exact hStep1
    have hRawSize : rawVals.size = args.size := by
      rw [Array.mapM_eq_mapM_toList] at hRaw
      cases hL : args.toList.mapM sc.arg with
      | error _ => simp [hL] at hRaw
      | ok zs =>
          simp only [hL, Functor.map, Except.map, Except.ok.injEq] at hRaw; subst rawVals
          have go : ∀ (xs : List Spec.Arg) (ys : List (Spec.Value .bits32)),
              xs.mapM sc.arg = .ok ys → ys.length = xs.length := by
            intro xs; induction xs with
            | nil => intro ys h; simp [pure, Except.pure] at h; subst ys; rfl
            | cons _ _ ih =>
                intro ys h; rw [List.mapM_cons] at h
                obtain ⟨_, _, h⟩ := bind_success h
                obtain ⟨vs, hVs, hEq⟩ := bind_success h
                simp only [pure, Except.pure, Except.ok.injEq] at hEq; subst ys; simp [ih vs hVs]
          simpa using go args.toList zs hL
    have hRawNonempty : rawVals.isEmpty = false := by
      simpa [Array.isEmpty, hRawSize] using hNonempty
    cases hBind : Spec.bindParams [] calleeDecl.params rawVals with
    | error err =>
        cases err with
        | failure why => exact False.elim (noFail_bindParams calleeDecl.params rawVals why hBind)
        | invalid =>
            right; refine ⟨n + 2, ?_⟩
            rw [Spec.atTime, hAt1]
            simp [Spec.step, Spec.advance, Spec.invoke, hFind, Spec.need, hBind,
              Bind.bind, Except.bind]
    | ok calleeEnv =>
        cases hCTy : ImpureType.ofExpr? calleeDecl.type with
        | none =>
            right; refine ⟨n + 2, ?_⟩
            rw [Spec.atTime, hAt1]
            simp [Spec.step, Spec.advance, Spec.invoke, hFind, Spec.need, hBind, hCTy,
              Bind.bind, Except.bind]
        | some calleeTy =>
            cases hIC : (mod.metaOf callee).initClass with
            | simpleGround | closedLazy | ioInit =>
                right; refine ⟨n + 2, ?_⟩
                rw [Spec.atTime, hAt1]
                simp [Spec.step, Spec.advance, Spec.invoke, hFind, Spec.need, hBind, hCTy,
                  hIC, hRawNonempty, Spec.ensure, Bind.bind, Except.bind]
            | initEffect | moduleInit =>
                right; refine ⟨n + 2, ?_⟩
                rw [Spec.atTime, hAt1]
                simp [Spec.step, Spec.advance, Spec.invoke, hFind, Spec.need, hBind, hCTy,
                  hIC, Spec.ensure, Bind.bind, Except.bind]
            | regular =>
                cases hLoad : calleeDecl.params.mapM (fun p => Spec.need (calleeEnv.lookup p.fvarId)) with
                | error err =>
                    cases err with
                    | failure why =>
                        have hNF : NoFail (calleeDecl.params.mapM (fun p => Spec.need (calleeEnv.lookup p.fvarId))) :=
                          noFail_arrayMapM (fun p => noFail_need _) calleeDecl.params
                        exact False.elim (hNF why hLoad)
                    | invalid =>
                        right; refine ⟨n + 2, ?_⟩
                        rw [Spec.atTime, hAt1]
                        have hInv : Spec.invoke mod oracle
                            ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩
                            callee rawVals = .error .invalid := by
                          unfold Spec.invoke
                          rw [hFind]
                          have hN1 : Spec.need (some calleeDecl) = .ok calleeDecl := rfl
                          have hN2 : Spec.need (some calleeTy) = .ok calleeTy := rfl
                          rw [hN1]; simp only [Bind.bind, Except.bind]
                          rw [hBind, hCTy, hN2]; simp only [hIC, hRawNonempty, Bool.not_false,
                            Spec.ensure, ↓reduceIte, hExtern]
                          change Except.bind (calleeDecl.params.mapM (fun p => Spec.need (calleeEnv.lookup p.fvarId))) _ = _
                          rw [hLoad]; rfl
                        simp [Spec.step, Spec.advance, hInv, Bind.bind, Except.bind]
                | ok extArgs =>
                    left
                    refine ⟨letTy, rawVals, calleeEnv, calleeTy, extArgs, hLetTy, hRaw,
                      hRawNonempty, hBind, rfl, rfl, hLoad, hAt1, ?_⟩
                    intro extRes hExtRes
                    have hInvEq : Spec.invoke mod oracle
                        ⟨.call callee rawVals, .bind sc d.fvarId letTy tail :: sFrames, rt⟩ callee rawVals =
                        (do
                          let (rt', v) ← extRes
                          return ⟨.ret v (mod.metaOf callee).resultMode,
                            .bind sc d.fvarId letTy tail :: sFrames, rt'⟩) := by
                      unfold Spec.invoke
                      rw [hFind]
                      have hN1 : Spec.need (some calleeDecl) = .ok calleeDecl := rfl
                      have hN2 : Spec.need (some calleeTy) = .ok calleeTy := rfl
                      rw [hN1]; simp only [Bind.bind, Except.bind]
                      rw [hBind, hCTy, hN2]; simp only [hIC, hRawNonempty, Bool.not_false,
                        Spec.ensure, ↓reduceIte, hExtern]
                      change Except.bind (calleeDecl.params.mapM (fun p => Spec.need (calleeEnv.lookup p.fvarId))) _ = _
                      rw [hLoad]
                      change Except.bind (Spec.external oracle _ rt) _ = _
                      rw [hExtRes]; rfl
                    cases extRes with
                    | error e =>
                        cases e with
                        | invalid =>
                            unfold Spec.step Spec.advance; dsimp only; rw [hInvEq]; rfl
                        | failure why =>
                            unfold Spec.step Spec.advance; dsimp only; rw [hInvEq]; rfl
                    | ok pair =>
                        rcases pair with ⟨rt', v⟩
                        unfold Spec.step Spec.advance; dsimp only; rw [hInvEq]; rfl
  · exact .inr ⟨n + 1, hFault1⟩

private theorem boundVals_eq_extArgs
    {ps : Array Spec.Param} {boundVals : List (Spec.Value .bits32)}
    {calleeEnv : Spec.Env .bits32} {extArgs : Array (Spec.Value .bits32)}
    (hLen : boundVals.length = ps.size)
    (hUnique : (ps.toList.map (fun p => p.fvarId.name)).Nodup)
    (hEnvShape : calleeEnv = (Spec.RC.pairs ps.toList boundVals).reverse)
    (hLoad : ps.mapM (fun p => Spec.need (calleeEnv.lookup p.fvarId)) = .ok extArgs) :
    extArgs = boundVals.toArray := by
  have hFVarNd : (ps.toList.map (·.fvarId)).Nodup := by
    have hMap : ps.toList.map (fun p => p.fvarId.name) = (ps.toList.map (·.fvarId)).map FVarId.name := by
      simp [List.map_map]
    rw [hMap] at hUnique
    exact List.Nodup.of_map FVarId.name hUnique
  have hLookupPair : ∀ (qs : List Spec.Param) (vs : List (Spec.Value .bits32)),
      vs.length = qs.length → (qs.map (·.fvarId)).Nodup →
      qs.mapM (fun p => Spec.need (((Spec.RC.pairs qs vs).reverse).lookup p.fvarId)) = .ok vs := by
    intro qs; induction qs with
    | nil => intro vs hL _; cases vs with | nil => rfl | cons _ _ => simp at hL
    | cons q qs' ih =>
        intro vs hL hNd
        cases vs with
        | nil => simp at hL
        | cons v vs' =>
            have hPC : Spec.RC.pairs (q :: qs') (v :: vs') = (q.fvarId, v) :: Spec.RC.pairs qs' vs' := rfl
            rw [hPC, List.reverse_cons]
            rw [List.map_cons] at hNd
            have hNdPair := List.nodup_cons.mp hNd
            have hNotIn : q.fvarId ∉ qs'.map (·.fvarId) := hNdPair.1
            have hNd' : (qs'.map (·.fvarId)).Nodup := hNdPair.2
            have hNotInRev : ((Spec.RC.pairs qs' vs').reverse).lookup q.fvarId = none := by
              have hKeys : ((Spec.RC.pairs qs' vs').reverse).map Prod.fst = (qs'.map (·.fvarId)).reverse := by
                have go : ∀ (a : List Spec.Param) (b : List (Spec.Value .bits32)),
                    b.length = a.length → (Spec.RC.pairs a b).map Prod.fst = a.map (·.fvarId) := by
                  intro a; induction a with
                  | nil => intro b _; cases b <;> rfl
                  | cons x xs ihA =>
                      intro b hb; cases b with
                      | nil => simp at hb
                      | cons y ys =>
                          have h1 : Spec.RC.pairs (x :: xs) (y :: ys) = (x.fvarId, y) :: Spec.RC.pairs xs ys := rfl
                          rw [h1, List.map_cons, ihA ys (by simpa using hb)]; rfl
                rw [List.map_reverse, go qs' vs' (by simpa using hL)]
              cases hLk : ((Spec.RC.pairs qs' vs').reverse).lookup q.fvarId with
              | none => rfl
              | some u =>
                  have hLookupMem : ∀ (l : List (FVarId × Spec.Value .bits32)),
                      l.lookup q.fvarId = some u → q.fvarId ∈ l.map Prod.fst := by
                    intro l; induction l with
                    | nil => intro h; cases h
                    | cons kv rest ihM =>
                        intro h; rcases kv with ⟨k1, v1⟩
                        simp only [List.lookup_cons] at h
                        cases hB : (q.fvarId == k1) with
                        | true =>
                            have hEqF : q.fvarId = k1 := by
                              rcases hq : q.fvarId with ⟨n1⟩
                              rcases hk : k1 with ⟨n2⟩
                              rw [hq, hk] at hB
                              have hN : (n1 == n2) = true := hB
                              exact congrArg FVarId.mk (beq_iff_eq.mp hN)
                            subst hEqF; exact List.mem_cons_self
                        | false =>
                            rw [hB] at h
                            exact List.mem_cons_of_mem _ (ihM h)
                  have hInKeys := hLookupMem _ hLk
                  rw [hKeys, List.mem_reverse] at hInKeys
                  exact False.elim (hNotIn hInKeys)
            have hStepHead : (((Spec.RC.pairs qs' vs').reverse ++ [(q.fvarId, v)]).lookup q.fvarId) = some v := by
              have goL : ∀ (l : List (FVarId × Spec.Value .bits32)),
                  l.lookup q.fvarId = none → (l ++ [(q.fvarId, v)]).lookup q.fvarId = some v := by
                intro l; induction l with
                | nil => intro _; simp
                | cons kv rest ihL =>
                    intro hN
                    rcases kv with ⟨k1, v1⟩
                    simp only [List.lookup_cons] at hN
                    cases hB : (q.fvarId == k1) with
                    | true => rw [hB] at hN; cases hN
                    | false =>
                        rw [hB] at hN
                        simp only [List.cons_append, List.lookup_cons, hB]
                        exact ihL hN
              exact goL _ hNotInRev
            have hStepTail : ∀ p ∈ qs',
                (((Spec.RC.pairs qs' vs').reverse ++ [(q.fvarId, v)]).lookup p.fvarId) =
                  ((Spec.RC.pairs qs' vs').reverse).lookup p.fvarId := by
              intro p hp
              have hNe : p.fvarId ≠ q.fvarId := fun hEq =>
                hNotIn (hEq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
              have hBeq : (p.fvarId == q.fvarId) = false := by
                cases h : p.fvarId == q.fvarId with
                | false => rfl
                | true =>
                    exfalso; apply hNe
                    rcases hp : p.fvarId with ⟨n1⟩
                    rcases hq : q.fvarId with ⟨n2⟩
                    rw [hp, hq] at h
                    have hN : (n1 == n2) = true := h
                    exact congrArg FVarId.mk (beq_iff_eq.mp hN)
              have goT : ∀ (l : List (FVarId × Spec.Value .bits32)),
                  (l ++ [(q.fvarId, v)]).lookup p.fvarId = l.lookup p.fvarId := by
                intro l; induction l with
                | nil => simp [List.lookup, hBeq]
                | cons kv rest ihL =>
                    rcases kv with ⟨k1, v1⟩
                    simp only [List.cons_append, List.lookup_cons]
                    cases p.fvarId == k1 <;> simp [ihL]
              exact goT _
            rw [List.mapM_cons, hStepHead]
            have hMapEq : qs'.mapM (fun p => Spec.need (((Spec.RC.pairs qs' vs').reverse ++ [(q.fvarId, v)]).lookup p.fvarId)) =
                qs'.mapM (fun p => Spec.need (((Spec.RC.pairs qs' vs').reverse).lookup p.fvarId)) := by
              have goM : ∀ (xs : List Spec.Param), (∀ p ∈ xs, p ∈ qs') →
                  xs.mapM (fun p => Spec.need (((Spec.RC.pairs qs' vs').reverse ++ [(q.fvarId, v)]).lookup p.fvarId)) =
                  xs.mapM (fun p => Spec.need (((Spec.RC.pairs qs' vs').reverse).lookup p.fvarId)) := by
                intro xs; induction xs with
                | nil => intro _; rfl
                | cons x xs ihM =>
                    intro hSub
                    rw [List.mapM_cons, List.mapM_cons, hStepTail x (hSub x List.mem_cons_self),
                      ihM (fun y hy => hSub y (List.mem_cons_of_mem _ hy))]
              exact goM qs' (fun _ h => h)
            rw [hMapEq, ih vs' (by simpa using hL) hNd']
            rfl
  rw [hEnvShape, Array.mapM_eq_mapM_toList] at hLoad
  rw [hLookupPair ps.toList boundVals (by simpa using hLen) hFVarNd] at hLoad
  simp only [Functor.map, Except.map, Except.ok.injEq] at hLoad
  exact hLoad.symm

private theorem inputs_of_bindParams_shape
    {ps : Array Spec.Param} {rawVals : Array (Spec.Value .bits32)}
    {boundVals : List (Spec.Value .bits32)} {calleeEnv : Spec.Env .bits32}
    (hBind : Spec.bindParams [] ps rawVals = .ok calleeEnv)
    (hBoundLen : boundVals.length = ps.size)
    (hEnvShape : calleeEnv = (Spec.RC.pairs ps.toList boundVals).reverse) :
    Spec.RC.Inputs ps.toList boundVals := by
  have hTyped := Spec.RC.bindParams_typed hBind
  have hSizeEq : ps.size = rawVals.size := hTyped.1
  rw [bind_eq [] hSizeEq] at hBind
  have go : ∀ (qs : List Spec.Param) (rs bs : List (Spec.Value .bits32)) (acc : Spec.Env .bits32),
      rs.length = qs.length → bs.length = qs.length →
      bindList acc qs rs = .ok ((Spec.RC.pairs qs bs).reverse ++ acc) →
      Spec.RC.Inputs qs bs := by
    intro qs; induction qs with
    | nil =>
        intro rs bs acc hR hB _
        have hBNil := List.eq_nil_of_length_eq_zero hB
        subst bs; exact .nil
    | cons q qs' ih =>
        intro rs bs acc hR hB hBL
        cases rs with
        | nil => simp at hR
        | cons r rs' =>
            cases bs with
            | nil => simp at hB
            | cons b bs' =>
                simp only [bindList] at hBL
                obtain ⟨t, hTyNeed, hBL⟩ := bind_success hBL
                have hTy : ImpureType.ofExpr? q.type = some t := by
                  unfold Spec.need at hTyNeed; split at hTyNeed <;> cases hTyNeed; assumption
                obtain ⟨v', hChk, hBL⟩ := bind_success hBL
                have hPC : Spec.RC.pairs (q :: qs') (b :: bs') = (q.fvarId, b) :: Spec.RC.pairs qs' bs' := rfl
                rw [hPC, List.reverse_cons, List.append_assoc, List.singleton_append] at hBL
                have hLenPair : ∀ (a : List Spec.Param) (c : List (Spec.Value .bits32)),
                    c.length = a.length → (Spec.RC.pairs a c).length = a.length := by
                  intro a; induction a with
                  | nil => intro c hc; cases c <;> simp [Spec.RC.pairs] at hc ⊢
                  | cons _ _ ihP =>
                      intro c hc; cases c with
                      | nil => simp at hc
                      | cons _ _ =>
                          change ((_, _) :: Spec.RC.pairs _ _).length = _
                          simp [ihP _ (by simpa using hc)]
                have hBindListLen : ∀ (a : List Spec.Param) (c : List (Spec.Value .bits32))
                    (initE outE : Spec.Env .bits32),
                    bindList initE a c = .ok outE →
                    outE.length = a.length + initE.length ∧
                    outE.drop a.length = initE := by
                  intro a; induction a with
                  | nil =>
                      intro c initE outE h
                      cases c with
                      | nil =>
                          unfold bindList at h
                          simp only [Except.ok.injEq] at h
                          subst outE; simp
                      | cons _ _ =>
                          unfold bindList at h
                          simp only [Except.ok.injEq] at h
                          subst outE; simp
                  | cons x xs ihL =>
                      intro c initE outE h
                      cases c with
                      | nil => cases h
                      | cons y ys =>
                          simp only [bindList] at h
                          obtain ⟨_, _, h⟩ := bind_success h
                          obtain ⟨_, _, h⟩ := bind_success h
                          obtain ⟨hL1, hD1⟩ := ihL ys _ outE h
                          refine ⟨by simp [hL1]; omega, ?_⟩
                          have hDrop : outE.drop (xs.length + 1) = (outE.drop xs.length).drop 1 := by
                            rw [List.drop_drop]
                          rw [List.length_cons, hDrop, hD1]; rfl
                have hDropEq := (hBindListLen qs' rs' ((q.fvarId, v') :: acc) _ hBL).2
                have hRevLen : (Spec.RC.pairs qs' bs').reverse.length = qs'.length := by
                  rw [List.length_reverse]; exact hLenPair qs' bs' (by simpa using hB)
                rw [List.drop_append, hRevLen, Nat.sub_self, List.drop_zero] at hDropEq
                rw [← hRevLen, List.drop_length, List.nil_append] at hDropEq
                have hBV : b = v' := by
                  have hHead := congrArg List.head? hDropEq
                  simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hHead
                  exact hHead.2
                subst v'
                have hInput1 : Spec.RC.HasType b t := by
                  unfold Spec.RC.HasType
                  unfold Spec.checkedValue at hChk
                  split at hChk
                  · next hEv =>
                      obtain ⟨_, _, hChk⟩ := bind_success hChk
                      simp only [pure, Except.pure, Except.ok.injEq] at hChk; subst b
                      have hMatches : (Spec.Value.erased : Spec.Value .bits32).matchesType t = true := by
                        cases t <;> first | rfl | cases hEv
                      simp [Spec.checkedValue, hEv, Spec.ensure,
                        Spec.Value.matchesType, Spec.Value.loc?, ImpureType.isObjectField,
                        Bind.bind, Except.bind, pure, Except.pure]; rfl
                  · next hNotEv =>
                      obtain ⟨_, hEns, hChk⟩ := bind_success hChk
                      simp only [pure, Except.pure, Except.ok.injEq] at hChk; subst r
                      have hM : b.matchesType t = true := by
                        unfold Spec.ensure at hEns; split at hEns <;> simp_all
                      simp [Spec.checkedValue, hNotEv, hM, Spec.ensure,
                        Bind.bind, Except.bind, pure, Except.pure]
                exact .cons hTy hInput1 (ih rs' bs' ((q.fvarId, b) :: acc)
                  (by simpa using hR) (by simpa using hB) hBL)
  exact go ps.toList rawVals.toList boundVals [] (by simpa using hSizeEq.symm)
    (by simpa using hBoundLen) (by simpa [hEnvShape] using hBind)

/-! ## Unreachability of `panicCore` under Tier-1 `Accepted` (`checkedExternal_of_accepted`) -/

private def unvisitedDecls (m : Spec.Module) (todo seen : List Name) : Nat :=
  (m.program.decls.toList.map (·.name)).eraseDups.countP
    (fun n => decide (n ∉ seen) || decide (n ∈ todo))

private theorem list_countP_le_of_imp {α : Type} {p q : α → Bool} {xs : List α}
    (hImp : ∀ a ∈ xs, q a = true → p a = true) :
    xs.countP q ≤ xs.countP p := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.countP_cons]
      have h1 := hImp a List.mem_cons_self
      have h2 := ih (fun z hz => hImp z (List.mem_cons_of_mem _ hz))
      cases hqa : q a <;> cases hpa : p a <;> simp_all
      omega

private theorem list_countP_lt_of_imp {α : Type} {p q : α → Bool} {xs : List α} {x : α}
    (hImp : ∀ a ∈ xs, q a = true → p a = true)
    (hMem : x ∈ xs) (hPx : p x = true) (hQx : q x = false) :
    xs.countP q < xs.countP p := by
  induction xs with
  | nil => cases hMem
  | cons a rest ih =>
      simp only [List.countP_cons]
      rcases List.mem_cons.mp hMem with rfl | hInRest
      · have hLe := list_countP_le_of_imp (fun z hz => hImp z (List.mem_cons_of_mem _ hz))
        simp [hPx, hQx]; omega
      · have hLt := ih (fun z hz => hImp z (List.mem_cons_of_mem _ hz)) hInRest
        have h1 := hImp a List.mem_cons_self
        cases hqa : q a <;> cases hpa : p a
        · simp_all
        · simp_all; omega
        · simp [hqa, hpa] at h1
        · simp_all

private theorem name_list_contains_iff {xs : List Name} {x : Name} :
    xs.contains x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons, ih]

private theorem reach_subset (m : Spec.Module) (fuel : Nat) (todo seen : List Name) :
    ∀ x ∈ seen, x ∈ Spec.RC.reach m fuel todo seen := by
  induction fuel generalizing todo seen with
  | zero => intro x hx; exact hx
  | succ k ih =>
      intro x hx
      simp only [Spec.RC.reach]
      split
      · exact hx
      · exact ih _ _ x (List.mem_append_right _ hx)

private theorem reach_closed (m : Spec.Module) (fuel : Nat) (todo seen : List Name)
    (hTodo : ∀ x ∈ todo, x ∈ seen)
    (hClosed : ∀ x ∈ seen, x ∉ todo → ∀ y ∈ Spec.RC.bodyCallees m x, y ∈ seen)
    (hFuel : unvisitedDecls m todo seen < fuel) :
    ∀ x ∈ Spec.RC.reach m fuel todo seen, ∀ y ∈ Spec.RC.bodyCallees m x,
      y ∈ Spec.RC.reach m fuel todo seen := by
  induction fuel generalizing todo seen with
  | zero => omega
  | succ k ih =>
      simp only [Spec.RC.reach]
      let next := (todo.flatMap (Spec.RC.bodyCallees m)).eraseDups.filter (!seen.contains ·)
      change ∀ x ∈ (if next.isEmpty then seen else Spec.RC.reach m k next (next ++ seen)),
        ∀ y ∈ Spec.RC.bodyCallees m x,
          y ∈ (if next.isEmpty then seen else Spec.RC.reach m k next (next ++ seen))
      by_cases hEmpty : next.isEmpty = true
      · simp only [hEmpty, ↓reduceIte]
        intro x hx y hy
        by_cases hInTodo : x ∈ todo
        · by_contra hNotSeen
          have hNotCont : seen.contains y = false := by
            cases hC : seen.contains y with
            | false => rfl
            | true => exact False.elim (hNotSeen (name_list_contains_iff.mp hC))
          have hInFlat : y ∈ todo.flatMap (Spec.RC.bodyCallees m) :=
            List.mem_flatMap.mpr ⟨x, hInTodo, hy⟩
          have hInNext : y ∈ next := by
            simp only [next, List.mem_filter, List.mem_eraseDups, Bool.not_eq_true']
            exact ⟨hInFlat, hNotCont⟩
          cases hNext : next with
          | nil => rw [hNext] at hInNext; cases hInNext
          | cons _ _ => simp [hNext] at hEmpty
        · exact hClosed x hx hInTodo y hy
      · simp only [hEmpty]
        have hNextNe : next ≠ [] := by
          intro hNil; rw [hNil] at hEmpty; simp at hEmpty
        obtain ⟨y0, ys0, hNextCons⟩ := List.exists_cons_of_ne_nil hNextNe
        have hy0Mem : y0 ∈ next := by rw [hNextCons]; exact List.mem_cons_self
        have hy0Flat : y0 ∈ todo.flatMap (Spec.RC.bodyCallees m) := by
          simp only [next, List.mem_filter, List.mem_eraseDups] at hy0Mem
          exact hy0Mem.1
        obtain ⟨x0, hx0Todo, hy0Call⟩ := List.mem_flatMap.mp hy0Flat
        have hx0Decl : x0 ∈ (m.program.decls.toList.map (·.name)).eraseDups := by
          unfold Spec.RC.bodyCallees at hy0Call
          cases hF : m.program.findDecl? x0 with
          | none => rw [hF] at hy0Call; cases hy0Call
          | some d0 =>
              have hMemD0 : d0 ∈ m.program.decls.toList := by
                simpa [Program.findDecl?] using Array.mem_of_find?_eq_some hF
              have hNameD0 : d0.name = x0 := by
                have hP := Array.find?_some hF; simpa using hP
              rw [List.mem_eraseDups]
              exact List.mem_map.mpr ⟨d0, hMemD0, hNameD0⟩
        have hDecr : unvisitedDecls m next (next ++ seen) < unvisitedDecls m todo seen := by
          apply list_countP_lt_of_imp (x := x0)
          · intro a _ hQ
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hQ ⊢
            rcases hQ with hNotIn | hInNext
            · left; intro hInS; exact hNotIn (List.mem_append_right _ hInS)
            · left
              simp only [next, List.mem_filter, Bool.not_eq_true'] at hInNext
              intro hInS
              have hC := name_list_contains_iff.mpr hInS
              rw [hC] at hInNext; cases hInNext.2
          · exact hx0Decl
          · simp only [Bool.or_eq_true, decide_eq_true_eq]
            exact .inr hx0Todo
          · have hx0Seen : x0 ∈ seen := hTodo x0 hx0Todo
            have hNotNew : x0 ∉ next := by
              intro hInN
              simp only [next, List.mem_filter, Bool.not_eq_true'] at hInN
              have hC := name_list_contains_iff.mpr hx0Seen
              rw [hC] at hInN; cases hInN.2
            have hInApp : x0 ∈ next ++ seen := List.mem_append_right _ hx0Seen
            simp [hInApp, hNotNew]
        apply ih next (next ++ seen)
        · intro z hz; exact List.mem_append_left _ hz
        · intro z hz hNotNext y hy
          rcases List.mem_append.mp hz with hInN | hInS
          · exact False.elim (hNotNext hInN)
          · by_cases hZTodo : z ∈ todo
            · by_cases hYSeen : y ∈ seen
              · exact List.mem_append_right _ hYSeen
              · apply List.mem_append_left
                have hNotContY : seen.contains y = false := by
                  cases hC : seen.contains y with
                  | false => rfl
                  | true => exact False.elim (hYSeen (name_list_contains_iff.mp hC))
                simp only [next, List.mem_filter, List.mem_eraseDups, Bool.not_eq_true']
                exact ⟨List.mem_flatMap.mpr ⟨z, hZTodo, hy⟩, hNotContY⟩
            · exact List.mem_append_right _ (hClosed z hInS hZTodo y hy)
        · omega

private theorem unvisitedDecls_le_size (m : Spec.Module) (todo seen : List Name) :
    unvisitedDecls m todo seen ≤ m.program.decls.size := by
  unfold unvisitedDecls
  have h1 := List.countP_le_length (p := fun n => decide (n ∉ seen) || decide (n ∈ todo))
    (l := (m.program.decls.toList.map (·.name)).eraseDups)
  have h2 : ((m.program.decls.toList.map (·.name)).eraseDups).length ≤
      (m.program.decls.toList.map (·.name)).length :=
    List.Sublist.length_le List.eraseDups_sublist
  have h3 : (m.program.decls.toList.map (·.name)).length = m.program.decls.size := by simp
  omega

/-- The three checks used to reconstruct a host rule for a reached
external declaration. -/
def CheckedExternal (f : Name) (d : Spec.Decl) (attr : ExternAttrData) : Prop :=
  Spec.isPanicCore f attr = false ∧ d.params.isEmpty = false ∧
    ∀ t, ImpureType.ofExpr? d.type = some t → (t == .erased || t == .void) = false

private theorem checkAll_extern {m : Spec.Module} {names fs : List Name} {ok}
    (hAll : Spec.RC.checkAll true .bits32 m names fs = .ok ok)
    {f : Name} {d : Spec.Decl} {attr : ExternAttrData}
    (hMem : f ∈ fs) (hFind : m.program.findDecl? f = some d) (hExt : d.value = .extern attr) :
    CheckedExternal f d attr := by
  induction fs with
  | nil => cases hMem
  | cons hd tl ih =>
      unfold Spec.RC.checkAll at hAll
      obtain ⟨_, hHere, hAll⟩ := bind_success hAll
      obtain ⟨rest, hRest, _⟩ := bind_success hAll
      rcases List.mem_cons.mp hMem with rfl | hInTl
      · unfold Spec.RC.checkDecl at hHere
        obtain ⟨⟨d0, hD0⟩, _, hHere⟩ := bind_success hHere
        have hEqD : d0 = d := Option.some.inj (hD0.symm.trans hFind)
        subst d0
        obtain ⟨⟨t0, ty0⟩, _, hHere⟩ := bind_success hHere
        dsimp only at hHere
        cases hEmpty : d.params.isEmpty with
        | true =>
            simp only [hEmpty, ↓reduceDIte] at hHere
            obtain ⟨_, _, hHere⟩ := bind_success hHere
            obtain ⟨_, _, hHere⟩ := bind_success hHere
            split at hHere
            · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hHere
            · rename_i k hK; rw [hExt] at hK; cases hK
        | false =>
            simp only [hEmpty, Bool.false_eq_true, ↓reduceDIte, Bind.bind, Except.bind,
              pure, Except.pure] at hHere
            obtain ⟨_, _, hHere⟩ := bind_success hHere
            obtain ⟨_, _, hHere⟩ := bind_success hHere
            split at hHere
            · rename_i k hK; rw [hExt] at hK; cases hK
            · rename_i attr0 hK
              rw [hExt] at hK; cases hK
              obtain ⟨_, _, hHere⟩ := bind_success hHere
              obtain ⟨leaf, _, hHere⟩ := bind_success hHere
              obtain ⟨value, _, _⟩ := bind_success hHere
              refine ⟨leaf.down, hEmpty, ?_⟩
              intro t ty
              cases ty0.symm.trans ty
              exact value.down
      · exact ih hRest hInTl

private inductive JoinsCalleesIn (names : List Name) : List (FVarId × Spec.Join .bits32) → Prop where
  | nil : JoinsCalleesIn names []
  | cons {k j rest} :
      (∀ g ∈ Spec.RC.callees j.decl.value, g ∈ names) →
      JoinsCalleesIn names j.joins →
      JoinsCalleesIn names rest →
      JoinsCalleesIn names ((k, j) :: rest)

private theorem joinsCalleesIn_lookup {names : List Name}
    {js : List (FVarId × Spec.Join .bits32)} {x : FVarId} {jc : Spec.Join .bits32}
    (hJs : JoinsCalleesIn names js) (hLook : js.lookup x = some jc) :
    (∀ g ∈ Spec.RC.callees jc.decl.value, g ∈ names) ∧ JoinsCalleesIn names jc.joins := by
  induction hJs with
  | nil => simp [List.lookup] at hLook
  | @cons k j rest hBody hJ hRest _ ihRest =>
      simp only [List.lookup_cons] at hLook
      cases hEq : (x == k) with
      | true =>
          rw [hEq] at hLook; cases hLook
          exact ⟨hBody, hJ⟩
      | false =>
          rw [hEq] at hLook
          exact ihRest hLook

private def FrameCalleesIn (names : List Name) : Spec.Frame .bits32 → Prop
  | .bind sc _ _ k => (∀ g ∈ Spec.RC.callees k, g ∈ names) ∧ JoinsCalleesIn names sc.joins
  | .ground | .cache _ => True
  | .apply _ | .init .. => False

private def ControlCalleesIn (entry : Name) (names : List Name) : Spec.Control .bits32 → Prop
  | .initialize ns e _ => ns = [] ∧ (e ∈ names ∨ e = entry)
  | .call f _ => f ∈ names ∨ f = entry
  | .code sc k => (∀ g ∈ Spec.RC.callees k, g ∈ names) ∧ JoinsCalleesIn names sc.joins
  | .ret _ _ => True
  | .apply _ _ => False

private def StateCalleesIn (entry : Name) (names : List Name) (s : Spec.State .bits32) : Prop :=
  ControlCalleesIn entry names s.control ∧ ∀ fr ∈ s.frames, FrameCalleesIn names fr

private theorem armCallees_mem {alts : List (LCNF.Alt .impure)} {alt : LCNF.Alt .impure}
    (hMem : alt ∈ alts) :
    ∀ g ∈ Spec.RC.callees alt.getCode, g ∈ Spec.RC.armCallees alts := by
  induction alts with
  | nil => cases hMem
  | cons a rest ih =>
      intro g hg
      simp only [Spec.RC.armCallees]
      rcases List.mem_cons.mp hMem with rfl | hInRest
      · exact List.mem_append_left _ hg
      · exact List.mem_append_right _ (ih hInRest g hg)

private theorem evalLet_nonCall_shape
    {m : Spec.Module} {policy : Spec.ExclusivityPolicy .bits32}
    {st next : Spec.State .bits32} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {k : Spec.Code}
    (hNoFap : ∀ f xs, d.value ≠ .fap f xs)
    (hNoFvar : ∀ x xs, d.value ≠ .fvar x xs)
    (hRun : Spec.evalLet m policy st sc d k = .ok next) :
    ∃ env' h', next = { st with control := .code { sc with env := env' } k, rt := { st.rt with heap := h' } } := by
  have hCont : ∀ {h' : Spec.Heap .bits32} {t : ImpureType} {v' : Spec.Value .bits32},
      Spec.continueLet { st with rt := { st.rt with heap := h' } } sc d.fvarId t k v' = .ok next →
      ∃ env' h'', next = { st with control := .code { sc with env := env' } k, rt := { st.rt with heap := h'' } } := by
    intro h' t v' hC
    unfold Spec.continueLet at hC
    obtain ⟨v'', _, hC⟩ := bind_success hC
    simp only [pure, Except.pure, Except.ok.injEq] at hC
    subst next; exact ⟨_, h', rfl⟩
  unfold Spec.evalLet at hRun
  obtain ⟨t, _, hRun⟩ := bind_success hRun
  cases hLV : d.value with
  | fap f xs => exact False.elim (hNoFap f xs hLV)
  | fvar x xs => exact False.elim (hNoFvar x xs hLV)
  | erased =>
      simp only [hLV, Bind.bind, Except.bind, pure, Except.pure] at hRun
      exact hCont hRun
  | reset _ _ | reuse _ _ _ _ =>
      simp [hLV, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRun
  | lit _ =>
      simp only [hLV] at hRun
      obtain ⟨⟨h', v'⟩, _, hRun⟩ := bind_success hRun
      exact hCont hRun
  | pap _ _ =>
      simp only [hLV] at hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      simp only [Bind.bind, Except.bind, pure, Except.pure] at hRun
      exact hCont hRun
  | ctor i _ =>
      simp only [hLV] at hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      cases hRef : i.isRef with
      | true =>
          simp only [hRef, ↓reduceIte] at hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hRun
          exact hCont hRun
      | false =>
          simp only [hRef, Bool.false_eq_true, ↓reduceIte] at hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hRun
          exact hCont hRun
  | oproj _ _ =>
      simp only [hLV] at hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      simp only [Bind.bind, Except.bind, pure, Except.pure] at hRun
      exact hCont hRun
  | uproj _ _ =>
      simp only [hLV] at hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      simp only [Bind.bind, Except.bind, pure, Except.pure] at hRun
      exact hCont hRun
  | sproj _ _ _ =>
      simp only [hLV] at hRun
      cases t with
      | scalar _ =>
          simp only at hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hRun
          exact hCont hRun
      | _ => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRun
  | box _ _ =>
      simp only [hLV] at hRun
      obtain ⟨v0, _, hRun⟩ := bind_success hRun
      cases v0 with
      | scalar sv =>
          simp only at hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          split at hRun
          · obtain ⟨_, _, hRun⟩ := bind_success hRun
            simp only [Bind.bind, Except.bind, pure, Except.pure] at hRun
            exact hCont hRun
          · simp only [Bind.bind, Except.bind, pure, Except.pure] at hRun
            exact hCont hRun
      | _ => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRun
  | unbox _ =>
      simp only [hLV] at hRun
      cases t with
      | scalar _ =>
          simp only at hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          obtain ⟨_, _, hRun⟩ := bind_success hRun
          simp only [Bind.bind, Except.bind, pure, Except.pure] at hRun
          exact hCont hRun
      | _ => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRun
  | isShared _ =>
      simp only [hLV] at hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      obtain ⟨_, _, hRun⟩ := bind_success hRun
      simp only [Bind.bind, Except.bind, pure, Except.pure] at hRun
      exact hCont hRun
  | proj _ _ _ h | const _ _ _ h => nomatch h

/-- A reached direct external call has a checked parameter list and a
represented result, and cannot be a panic reporter. -/
theorem checkedExternal_of_accepted
    {mod : Spec.Module} {entry : Name} {oracle : Spec.ExternalOracle .bits32}
    {input : SourceInput} {n : Nat} {sc : Spec.Scope .bits32}
    {d : LCNF.LetDecl .impure} {callee : Name} {args : Array Spec.Arg}
    {tail : Spec.Code} {calleeDecl : Spec.Decl} {attr : ExternAttrData}
    {sFrames : List (Spec.Frame .bits32)} {rt : Spec.Runtime .bits32}
    (accepted : Accepted mod entry)
    (entryArgs : Spec.EntryArgs mod entry input.args input.base)
    (initialOwned : Spec.Owned mod (Spec.start mod entry input.args input.rt) [] Spec.noSlots input.base)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (atCall : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
      (Spec.start mod entry input.args input.rt) n = .inr ⟨.code sc (.let d tail), sFrames, rt⟩)
    (hVal : d.value = .fap callee args)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hExtern : calleeDecl.value = .extern attr) :
    CheckedExternal callee calleeDecl attr := by
  have hCert : ∃ cert, Spec.RC.certify true .bits32 mod entry = .ok cert := by
    unfold Accepted Spec.checkTier1Ownership Spec.checkWith at accepted
    split at accepted
    · cases accepted
    · cases hC : Spec.RC.certify true .bits32 mod entry with
      | error _ => rw [hC] at accepted; cases accepted
      | ok cert => exact ⟨cert, rfl⟩
  obtain ⟨cert, hCertOk⟩ := hCert
  have hCertData : ∃ (names : List Name) (entryDecl : Spec.Decl),
      mod.initOrder = [] ∧
      mod.program.findDecl? entry = some entryDecl ∧
      (∀ f ∈ names, ∀ d' attr', mod.program.findDecl? f = some d' → d'.value = .extern attr' →
        CheckedExternal f d' attr') ∧
      (∀ f ∈ names, ∀ g ∈ Spec.RC.bodyCallees mod f, g ∈ names) ∧
      (entry ∈ names ∨ ∃ k, entryDecl.value = .code k ∧ ∀ g ∈ Spec.RC.callees k, g ∈ names) := by
    unfold Spec.RC.certify at hCertOk
    obtain ⟨hInit, _, hCertOk⟩ := bind_success hCertOk
    obtain ⟨⟨entryDecl, hEntryFind⟩, _, hCertOk⟩ := bind_success hCertOk
    obtain ⟨⟨entryTy, _⟩, _, hCertOk⟩ := bind_success hCertOk
    dsimp only at hCertOk
    cases hEmpty : entryDecl.params.isEmpty with
    | true =>
        simp only [hEmpty, ↓reduceDIte] at hCertOk
        obtain ⟨_, _, hCertOk⟩ := bind_success hCertOk
        split at hCertOk
        · simp [throw, throwThe, MonadExceptOf.throw] at hCertOk
        · rename_i k hEV
          obtain ⟨good, hCheckAll, _⟩ := bind_success hCertOk
          let first := (Spec.RC.callees k).eraseDups
          let names := Spec.RC.reach mod (mod.program.decls.size + 1) first first
          refine ⟨names, entryDecl, hInit.down, hEntryFind,
            fun f hf d' attr' hFd hEx => checkAll_extern hCheckAll hf hFd hEx,
            reach_closed mod (mod.program.decls.size + 1) first first (fun _ h => h)
              (fun _ h hN => False.elim (hN h))
              (Nat.lt_succ_of_le (unvisitedDecls_le_size mod first first)),
            .inr ⟨k, hEV, fun g hg =>
              reach_subset mod (mod.program.decls.size + 1) first first g
                (List.mem_eraseDups.mpr hg)⟩⟩
    | false =>
        simp only [hEmpty, Bool.false_eq_true, ↓reduceDIte] at hCertOk
        obtain ⟨good, hCheckAll, hCertOk⟩ := bind_success hCertOk
        obtain ⟨here, _, _⟩ := bind_success hCertOk
        let names := Spec.RC.reach mod (mod.program.decls.size + 1) [entry] [entry]
        refine ⟨names, entryDecl, hInit.down, hEntryFind,
          fun f hf d' attr' hFd hEx => checkAll_extern hCheckAll hf hFd hEx,
          reach_closed mod (mod.program.decls.size + 1) [entry] [entry] (fun _ h => h)
            (fun _ h hN => False.elim (hN h))
            (Nat.lt_succ_of_le (unvisitedDecls_le_size mod [entry] [entry])),
          .inl here.down⟩
  obtain ⟨names, entryDecl, hInitEmpty, hEntryFind, hNoPanicNames, hClosedNames, hEntryOk⟩ :=
    hCertData
  have hReachInv : ∀ (k : Nat) (s : Spec.State .bits32),
      Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
        (Spec.start mod entry input.args input.rt) k = .inr s →
      StateCalleesIn entry names s := by
    intro k
    induction k with
    | zero =>
        intro s hAt
        simp only [Spec.atTime, Sum.inr.injEq] at hAt; subst s
        exact ⟨⟨hInitEmpty, .inr rfl⟩, fun _ h => by cases h⟩
    | succ k ih =>
        intro next hAt
        rw [Spec.atTime] at hAt
        cases hPrev : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) k with
        | inl b => rw [hPrev] at hAt; cases hAt
        | inr s =>
            rw [hPrev] at hAt
            have hInvS := ih s hPrev
            have hRepS := checked_representation accepted entryArgs initialOwned admissible hPrev
            simp only [Spec.step] at hAt
            cases hAdv : Spec.advance mod (Spec.stickyRcPolicy .bits32) oracle s with
            | error e => rw [hAdv] at hAt; cases e <;> cases hAt
            | ok tr =>
                rw [hAdv] at hAt
                cases tr with
                | inl _ => cases hAt
                | inr next' =>
                    cases hAt
                    rcases s with ⟨ctrl, frames, rtS⟩
                    rcases hInvS with ⟨hCtrl, hFrames⟩
                    cases ctrl with
                    | «initialize» ns e xs =>
                        obtain ⟨rfl, hE⟩ := hCtrl
                        simp only [Spec.advance, Spec.initNext, Bind.bind, Except.bind,
                          pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hAdv
                        subst next
                        exact ⟨hE, hFrames⟩
                    | apply v xs => exact False.elim hCtrl
                    | call f xs =>
                        simp only [Spec.advance] at hAdv
                        obtain ⟨s', hInvk, hEq⟩ := bind_success hAdv
                        simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEq
                        subst s'
                        unfold Spec.invoke at hInvk
                        obtain ⟨d0, hFind0, hInvk⟩ := bind_success hInvk
                        have hFd0 : mod.program.findDecl? f = some d0 := by
                          unfold Spec.need at hFind0; split at hFind0 <;> cases hFind0; assumption
                        obtain ⟨env0, _, hInvk⟩ := bind_success hInvk
                        obtain ⟨res0, _, hInvk⟩ := bind_success hInvk
                        have hFramesPost : ∀ (fr' : List (Spec.Frame .bits32))
                            (hFrOk : ∀ x ∈ fr', FrameCalleesIn names x),
                            ((match d0.value with
                            | .code body => pure { control := .code { env := env0, result := some res0 } body, frames := fr', rt := rtS }
                            | .extern attr => do
                                let args ← d0.params.mapM fun p => Spec.need (env0.lookup p.fvarId)
                                let req := Spec.Request.mk f d0.params res0 args (mod.metaOf f).publicIO attr (mod.metaOf f).resultMode
                                let (rt, v) ← Spec.external oracle req rtS
                                pure ⟨.ret v (mod.metaOf f).resultMode, fr', rt⟩) :
                              Spec.Exec (Spec.State .bits32)) = .ok next →
                            StateCalleesIn entry names next := by
                          intro fr' hFrOk hBodyStep
                          cases hDV : d0.value with
                          | code body =>
                              simp only [hDV, pure, Except.pure, Except.ok.injEq] at hBodyStep
                              subst next
                              refine ⟨⟨?_, .nil⟩, hFrOk⟩
                              have hBodyCallees : Spec.RC.bodyCallees mod f = Spec.RC.callees body := by
                                unfold Spec.RC.bodyCallees
                                rw [hFd0]
                                cases d0
                                simp only at hDV
                                rw [hDV]
                              have hBodyIn : ∀ g ∈ Spec.RC.callees body, g ∈ names := by
                                rcases hCtrl with hInN | hEqF
                                · intro g hg
                                  apply hClosedNames f hInN g
                                  rw [hBodyCallees]; exact hg
                                · subst f
                                  rcases hEntryOk with hInN | ⟨kE, hKE, hCalE⟩
                                  · intro g hg
                                    apply hClosedNames entry hInN g
                                    rw [hBodyCallees]; exact hg
                                  · have hEqD : d0 = entryDecl := Option.some.inj (hFd0.symm.trans hEntryFind)
                                    subst d0
                                    rw [hKE] at hDV; cases hDV
                                    exact hCalE
                              exact hBodyIn
                          | extern attr0 =>
                              simp only [hDV] at hBodyStep
                              obtain ⟨_, _, hBodyStep⟩ := bind_success hBodyStep
                              obtain ⟨⟨_, _⟩, _, hBodyStep⟩ := bind_success hBodyStep
                              simp only [pure, Except.pure, Except.ok.injEq] at hBodyStep
                              subst next
                              exact ⟨trivial, hFrOk⟩
                        cases hIC : (mod.metaOf f).initClass with
                        | simpleGround =>
                            simp only [hIC] at hInvk
                            obtain ⟨_, _, hInvk⟩ := bind_success hInvk
                            exact hFramesPost (.ground :: frames) (fun fr hfr => by
                              rcases List.mem_cons.mp hfr with rfl | hT
                              · trivial
                              · exact hFrames fr hT) hInvk
                        | closedLazy | ioInit =>
                            simp only [hIC] at hInvk
                            obtain ⟨_, _, hInvk⟩ := bind_success hInvk
                            cases hLk : rtS.globals.lookup f with
                            | some v =>
                                simp only [hLk, pure, Except.pure, Except.ok.injEq] at hInvk
                                subst next; exact ⟨trivial, hFrames⟩
                            | none =>
                                simp only [hLk] at hInvk
                                split at hInvk
                                · cases hInvk
                                · obtain ⟨_, _, hInvk⟩ := bind_success hInvk
                                  exact hFramesPost (.cache f :: frames) (fun fr hfr => by
                                    rcases List.mem_cons.mp hfr with rfl | hT
                                    · trivial
                                    · exact hFrames fr hT) hInvk
                        | regular | initEffect | moduleInit =>
                            simp only [hIC] at hInvk
                            obtain ⟨_, _, hInvk⟩ := bind_success hInvk
                            exact hFramesPost frames hFrames hInvk
                    | ret v mode =>
                        simp only [Spec.advance] at hAdv
                        cases frames with
                        | nil =>
                            obtain ⟨_, _, hAdv⟩ := bind_success hAdv
                            simp [pure, Except.pure] at hAdv
                        | cons fr restFr =>
                            have hFrHead : FrameCalleesIn names fr := hFrames fr List.mem_cons_self
                            have hFrTail : ∀ x ∈ restFr, FrameCalleesIn names x :=
                              fun x hx => hFrames x (List.mem_cons_of_mem _ hx)
                            cases fr with
                            | apply _ => exact False.elim hFrHead
                            | init _ _ _ _ _ => exact False.elim hFrHead
                            | ground =>
                                simp only at hAdv
                                obtain ⟨_, _, hAdv⟩ := bind_success hAdv
                                simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hAdv
                                subst next; exact ⟨trivial, hFrTail⟩
                            | cache _ =>
                                simp only at hAdv
                                obtain ⟨_, _, hAdv⟩ := bind_success hAdv
                                simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hAdv
                                subst next; exact ⟨trivial, hFrTail⟩
                            | bind scB xB tB kB =>
                                simp only at hAdv
                                obtain ⟨s', hCont, hEq⟩ := bind_success hAdv
                                simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEq
                                subst s'
                                unfold Spec.continueLet at hCont
                                obtain ⟨_, _, hCont⟩ := bind_success hCont
                                simp only [pure, Except.pure, Except.ok.injEq] at hCont
                                subst next
                                exact ⟨hFrHead, hFrTail⟩
                    | code scS bodyS =>
                        simp only [Spec.advance] at hAdv
                        obtain ⟨s', hRun, hEq⟩ := bind_success hAdv
                        simp only [pure, Except.pure, Except.ok.injEq, Sum.inr.injEq] at hEq
                        subst s'
                        rcases hCtrl with ⟨hBodyCal, hJoinsCal⟩
                        cases bodyS with
                        | «let» dL kL =>
                            simp only [Spec.runCode] at hRun
                            cases hLV : dL.value with
                            | fap gL xsL =>
                                unfold Spec.evalLet at hRun
                                obtain ⟨tL, _, hRun⟩ := bind_success hRun
                                simp only [hLV] at hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                subst next
                                have hGIn : gL ∈ names :=
                                  hBodyCal gL (by simp [Spec.RC.callees, hLV])
                                have hKIn : ∀ g ∈ Spec.RC.callees kL, g ∈ names :=
                                  fun g hg => hBodyCal g (by simp [Spec.RC.callees, hLV, hg])
                                refine ⟨.inl hGIn, fun fr hfr => ?_⟩
                                rcases List.mem_cons.mp hfr with rfl | hT
                                · exact ⟨hKIn, hJoinsCal⟩
                                · exact hFrames fr hT
                            | fvar xL xsL =>
                                simp only [Spec.RC.Represented, Spec.RC.bindingCheck,
                                  Spec.RC.KeptProducer, Option.getD_some, hLV, Spec.RC.NonCall] at hRepS
                            | _ =>
                                obtain ⟨env', h', hEqN⟩ := evalLet_nonCall_shape
                                  (fun _ _ h => by rw [hLV] at h; cases h)
                                  (fun _ _ h => by rw [hLV] at h; cases h) hRun
                                subst next
                                refine ⟨⟨fun g hg => hBodyCal g (by simp [Spec.RC.callees, hLV, hg]),
                                  hJoinsCal⟩, hFrames⟩
                        | jp jdL kL =>
                            simp only [Spec.runCode, pure, Except.pure, Except.ok.injEq] at hRun
                            subst next
                            refine ⟨⟨fun g hg => hBodyCal g (by simp [Spec.RC.callees, hg]),
                              .cons (fun g hg => hBodyCal g (by simp [Spec.RC.callees, hg]))
                                hJoinsCal hJoinsCal⟩, hFrames⟩
                        | jmp jL argsL =>
                            simp only [Spec.runCode] at hRun
                            obtain ⟨jc, hLookNeed, hRun⟩ := bind_success hRun
                            have hLook : scS.joins.lookup jL = some jc := by
                              unfold Spec.need at hLookNeed; split at hLookNeed <;> cases hLookNeed; assumption
                            obtain ⟨_, _, hRun⟩ := bind_success hRun
                            obtain ⟨_, _, hRun⟩ := bind_success hRun
                            simp only [pure, Except.pure, Except.ok.injEq] at hRun
                            subst next
                            exact ⟨joinsCalleesIn_lookup hJoinsCal hLook, hFrames⟩
                        | «return» xL =>
                            simp only [Spec.runCode] at hRun
                            obtain ⟨_, _, hRun⟩ := bind_success hRun
                            cases hRes : scS.result with
                            | some _ =>
                                simp only [hRes] at hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                subst next
                                exact ⟨trivial, hFrames⟩
                            | none =>
                                simp only [hRes, Bind.bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hRun
                                subst next
                                exact ⟨trivial, hFrames⟩
                        | unreach _ => simp [Spec.runCode, throw, throwThe, MonadExceptOf.throw] at hRun
                        | cases csL =>
                            simp only [Spec.runCode] at hRun
                            obtain ⟨_, _, hRun⟩ := bind_success hRun
                            obtain ⟨_, _, hRun⟩ := bind_success hRun
                            obtain ⟨alt, hAltNeed, hRun⟩ := bind_success hRun
                            have hAltMem : alt ∈ csL.alts.toList := by
                              unfold Spec.need at hAltNeed
                              split at hAltNeed <;> cases hAltNeed
                              rename_i hFindAlt
                              simpa using Array.mem_of_find?_eq_some hFindAlt
                            have hEqNext : next = { control := .code scS alt.getCode, frames, rt := rtS } := by
                              cases alt with
                              | default _ =>
                                  simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                  exact hRun.symm
                              | ctorAlt info _ =>
                                  cases hRef : info.isRef with
                                  | false =>
                                      simp only [hRef, Bool.false_eq_true, ↓reduceIte,
                                        pure, Except.pure, Except.ok.injEq] at hRun
                                      exact hRun.symm
                                  | true =>
                                      simp only [hRef, ↓reduceIte] at hRun
                                      obtain ⟨_, _, hRun⟩ := bind_success hRun
                                      simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                      exact hRun.symm
                              | alt _ _ _ h => nomatch h
                            subst next
                            exact ⟨⟨fun g hg => hBodyCal g (by
                              simpa [Spec.RC.callees] using armCallees_mem hAltMem g hg),
                              hJoinsCal⟩, hFrames⟩
                        | inc xL nL chL persL kL =>
                            simp only [Spec.runCode] at hRun
                            cases persL with
                            | true =>
                                simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun
                                subst next
                                exact ⟨⟨fun g hg => hBodyCal g (by simpa [Spec.RC.callees] using hg),
                                  hJoinsCal⟩, hFrames⟩
                            | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                subst next
                                exact ⟨⟨fun g hg => hBodyCal g (by simpa [Spec.RC.callees] using hg),
                                  hJoinsCal⟩, hFrames⟩
                        | dec xL nL chL persL cntL kL =>
                            simp only [Spec.runCode] at hRun
                            obtain ⟨_, _, hRun⟩ := bind_success hRun
                            cases persL with
                            | true =>
                                simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at hRun
                                subst next
                                exact ⟨⟨fun g hg => hBodyCal g (by simpa [Spec.RC.callees] using hg),
                                  hJoinsCal⟩, hFrames⟩
                            | false =>
                                simp only [Bool.false_eq_true, ↓reduceIte] at hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                subst next
                                exact ⟨⟨fun g hg => hBodyCal g (by simpa [Spec.RC.callees] using hg),
                                  hJoinsCal⟩, hFrames⟩
                        | del xL kL =>
                            simp only [Spec.runCode] at hRun
                            obtain ⟨vL, _, hRun⟩ := bind_success hRun
                            cases vL with
                            | erased =>
                                simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                subst next
                                exact ⟨⟨fun g hg => hBodyCal g (by simpa [Spec.RC.callees] using hg),
                                  hJoinsCal⟩, hFrames⟩
                            | _ =>
                                simp only at hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                obtain ⟨cL, _, hRun⟩ := bind_success hRun
                                cases hObj : cL.object with
                                | ctor _ =>
                                    simp only [hObj] at hRun
                                    obtain ⟨_, _, hRun⟩ := bind_success hRun
                                    simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                    subst next
                                    exact ⟨⟨fun g hg => hBodyCal g (by simpa [Spec.RC.callees] using hg),
                                      hJoinsCal⟩, hFrames⟩
                                | _ => simp [hObj, throw, throwThe, MonadExceptOf.throw] at hRun
                        | oset xL iL yL kL =>
                            simp only [Spec.runCode] at hRun
                            obtain ⟨vL, _, hRun⟩ := bind_success hRun
                            cases vL with
                            | scalar _ => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hRun
                            | _ =>
                                simp only at hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                subst next
                                exact ⟨⟨fun g hg => hBodyCal g (by simpa [Spec.RC.callees] using hg),
                                  hJoinsCal⟩, hFrames⟩
                        | uset xL iL yL kL =>
                            simp only [Spec.runCode] at hRun
                            obtain ⟨vL, _, hRun⟩ := bind_success hRun
                            cases vL with
                            | scalar sv =>
                                cases sv with
                                | usize _ =>
                                    simp only at hRun
                                    obtain ⟨_, _, hRun⟩ := bind_success hRun
                                    obtain ⟨_, _, hRun⟩ := bind_success hRun
                                    simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                    subst next
                                    exact ⟨⟨fun g hg => hBodyCal g (by simpa [Spec.RC.callees] using hg),
                                      hJoinsCal⟩, hFrames⟩
                                | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
                            | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
                        | sset xL iL offL yL tyL kL =>
                            simp only [Spec.runCode] at hRun
                            obtain ⟨vL, _, hRun⟩ := bind_success hRun
                            cases vL with
                            | scalar _ =>
                                simp only at hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                obtain ⟨_, _, hRun⟩ := bind_success hRun
                                simp only [pure, Except.pure, Except.ok.injEq] at hRun
                                subst next
                                exact ⟨⟨fun g hg => hBodyCal g (by simpa [Spec.RC.callees] using hg),
                                  hJoinsCal⟩, hFrames⟩
                            | _ => simp [throw, throwThe, MonadExceptOf.throw] at hRun
                        | setTag xL nL kL =>
                            simp only [Spec.runCode] at hRun
                            obtain ⟨_, _, hRun⟩ := bind_success hRun
                            obtain ⟨_, _, hRun⟩ := bind_success hRun
                            obtain ⟨_, _, hRun⟩ := bind_success hRun
                            simp only [pure, Except.pure, Except.ok.injEq] at hRun
                            subst next
                            exact ⟨⟨fun g hg => hBodyCal g (by simpa [Spec.RC.callees] using hg),
                              hJoinsCal⟩, hFrames⟩
                        | «fun» _ _ h => nomatch h
  have hAtInv := hReachInv n _ atCall
  have hCalleeIn : callee ∈ names := hAtInv.1.1 callee (by simp [Spec.RC.callees, hVal])
  exact hNoPanicNames callee hCalleeIn calleeDecl attr hFind hExtern

/-! ## Standalone panic reporter step -/

set_option maxHeartbeats 1600000 in
/-- A panic reporter needs the checked erased arguments and the correct
default for an erased return. This statement concerns those local
hypotheses without assuming Tier 1 acceptance, which would exclude the
call. The main simulation uses the checker exclusion directly. -/
theorem panicCore_externalCall_outcome {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (hCheckedMod : Spec.checkModule .bits32 mod)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (customFrameMono :
      ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (externalImports : ExternalImportMap mod art)
    (initialExternals : initial.store.host.externals = services.externals tgt)
    (panicService : PanicCoreReporterLaw services mod tables tgt reuse)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
      CustomFrame budgetGuard input init am0 initial reuse)
    (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
    (calleeDecl : Spec.Decl) (attr : ExternAttrData)
    (hBody : st.body = .let d tail) (hVal : d.value = .fap callee args)
    (hNonempty : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hExtern : calleeDecl.value = .extern attr)
    (hIsPanic : Spec.isPanicCore callee attr = true)
    (hErasedArgs : ∀ (i : Nat) p a, calleeDecl.params[i]? = some p → args[i]? = some a →
      ImpureType.ofExpr? p.type = some .erased → st.sc.arg a = .ok .erased)
    (panicReturnNotCoerced : ∀ (v msg : Spec.Value .bits32),
        ImpureType.ofExpr? calleeDecl.type = some .erased →
        (∃ letTy rawVals calleeEnv,
          ImpureType.ofExpr? d.type = some letTy ∧
          args.mapM st.sc.arg = .ok rawVals ∧
          Spec.bindParams [] calleeDecl.params rawVals = .ok calleeEnv ∧
          calleeDecl.params.mapM (fun p => Spec.need (calleeEnv.lookup p.fvarId)) =
            .ok #[.erased, v, msg]) → v = .erased) :
    Nonempty (GeneralStepOutcome st) := by
  have hValidatedMod := adapt_source_valid art.adaptedFromSource
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  rcases external_preInvoke_or_fault hSrcAt hVal hNonempty hFind hExtern with
    ⟨letTy, rawVals, calleeEnv, calleeTy, extArgs, hLetTy, hRaw, hRawNonempty,
      hBind, hCalleeTy, hReg, hLoad, hAt1, hInvokeEq⟩ | ⟨faultN, hFault⟩
  · -- Pre-invoke succeeded; inspect `Spec.external oracle req st.rt` (which runs `reportPanic`)
    let req : Spec.Request .bits32 :=
      ⟨callee, calleeDecl.params, calleeTy, extArgs, (mod.metaOf callee).publicIO,
        attr, (mod.metaOf callee).resultMode⟩
    cases hExt : Spec.external oracle req st.rt with
    | error err =>
        cases err with
        | failure why =>
            -- Impossible: `reportPanic` and `Spec.external` on `isPanicCore = true` never throw `.failure`.
            exfalso
            unfold Spec.external at hExt
            simp only [req, hIsPanic, ↓reduceIte] at hExt
            cases hRep : Spec.reportPanic req st.rt with
            | error e =>
                cases e with
                | failure w => exact noFail_reportPanic req st.rt w hRep
                | invalid => rw [hRep] at hExt; simp [Bind.bind, Except.bind] at hExt
            | ok rep =>
                rw [hRep] at hExt
                have hRepOk : ∃ v h, rep = .ok v h st.rt.world none := by
                  unfold Spec.reportPanic at hRep
                  cases hAL : req.args.toList with
                  | nil => rw [hAL] at hRep; cases hRep
                  | cons a0 r0 =>
                      rw [hAL] at hRep
                      cases a0 with
                      | erased =>
                          cases r0 with
                          | nil => cases hRep
                          | cons a1 r1 =>
                              cases r1 with
                              | nil => cases hRep
                              | cons a2 r2 =>
                                  cases r2 with
                                  | cons _ _ => cases hRep
                                  | nil =>
                                      cases hPL : req.params.toList with
                                      | nil => rw [hPL] at hRep; cases hRep
                                      | cons p0 pr0 =>
                                          rw [hPL] at hRep
                                          cases pr0 with
                                          | nil => cases hRep
                                          | cons p1 pr1 =>
                                              cases pr1 with
                                              | nil => cases hRep
                                              | cons p2 pr2 =>
                                                  cases pr2 with
                                                  | cons _ _ => cases hRep
                                                  | nil =>
                                                      obtain ⟨_, _, hRep⟩ := bind_success hRep
                                                      obtain ⟨_, _, hRep⟩ := bind_success hRep
                                                      obtain ⟨cell, _, hRep⟩ := bind_success hRep
                                                      cases hObj : cell.object with
                                                      | string _ =>
                                                          rw [hObj] at hRep
                                                          obtain ⟨_, _, hRep⟩ := bind_success hRep
                                                          obtain ⟨h2, _, hRep⟩ := bind_success hRep
                                                          simp only [pure, Except.pure, Except.ok.injEq] at hRep
                                                          exact ⟨a1, h2, hRep.symm⟩
                                                      | _ => rw [hObj] at hRep; cases hRep
                      | _ => cases hRep
                obtain ⟨v0, h0, rfl⟩ := hRepOk
                simp only [Bind.bind, Except.bind] at hExt
                cases hChk0 : Spec.checkedValue v0 req.result with
                | error e =>
                    cases e with
                    | failure w => exact noFail_checkedValue v0 req.result w hChk0
                    | invalid => rw [hChk0] at hExt; cases hExt
                | ok v1 =>
                    rw [hChk0] at hExt
                    cases hSz0 : Spec.ensure .fir (st.rt.heap.size ≤ h0.size) with
                    | error e =>
                        cases e with
                        | failure w => exact noFail_ensure _ _ w hSz0
                        | invalid => rw [hSz0] at hExt; cases hExt
                    | ok u1 =>
                        rw [hSz0] at hExt
                        cases hPub0 : (mod.metaOf callee).publicIO with
                        | true =>
                            simp only [hPub0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExt
                            have hNF : NoFail (do
                                let aO ← extArgs.mapM (Spec.observe st.rt.heap)
                                let rO ← Spec.observe h0 v1
                                let ev : Spec.Event .bits32 := ⟨callee, aO, rO, st.rt.world, none⟩
                                pure ({ st.rt with heap := h0, world := st.rt.world, trace := st.rt.trace.push ev }, v1)) :=
                              noFail_bind (noFail_arrayMapM (noFail_observe st.rt.heap) extArgs) fun _ =>
                                noFail_bind (noFail_observe h0 v1) fun _ => noFail_pure _
                            exact hNF why hExt
                        | false =>
                            simp only [hPub0, Bool.not_false, ↓reduceIte, beq_self_eq_true,
                              Spec.ensure, pure, Except.pure] at hExt
                            have hNF : NoFail (do
                                let aO ← extArgs.mapM (Spec.observe st.rt.heap)
                                let rO ← Spec.observe h0 v1
                                let ev : Spec.Event .bits32 := ⟨callee, aO, rO, st.rt.world, none⟩
                                pure ({ st.rt with heap := h0, world := st.rt.world, trace := st.rt.trace.push ev }, v1)) :=
                              noFail_bind (noFail_arrayMapM (noFail_observe st.rt.heap) extArgs) fun _ =>
                                noFail_bind (noFail_observe h0 v1) fun _ => noFail_pure _
                            exact hNF why hExt
        | invalid =>
            have hWrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                (Spec.start mod entry input.args input.rt) (st.n + 2) =
                .inl (.goesWrong st.rt.trace) := by
              rw [Spec.atTime, hAt1]
              exact hInvokeEq _ hExt
            exact ⟨.sourceFault (st.n + 2) st.rt.trace hWrong rfl⟩
    | ok pair =>
        rcases pair with ⟨nextRt, vRet⟩
        -- Unpack `Spec.external` and `Spec.reportPanic`
        have hExtOrig := hExt
        unfold Spec.external at hExt
        simp only [req, hIsPanic, ↓reduceIte] at hExt
        obtain ⟨rep, hRep, hExt⟩ := bind_success hExt
        have hRepShape : ∃ (v msg : Spec.Value .bits32) (first inst text : Spec.Param)
            (loc : Spec.Location) (cell : Spec.HeapCell .bits32) (message : String)
            (retained h : Spec.Heap .bits32),
            extArgs = #[.erased, v, msg] ∧
            calleeDecl.params = #[first, inst, text] ∧
            inst.borrow = true ∧ text.borrow = false ∧
            msg.loc? = some loc ∧ Spec.live st.rt.heap loc = .ok cell ∧
            cell.object = .string message ∧
            Spec.retains st.rt.heap v = .ok retained ∧
            Spec.release retained msg = .ok h ∧
            rep = .ok v h st.rt.world none := by
          unfold Spec.reportPanic at hRep
          cases hA : extArgs.toList with
          | nil => rw [hA] at hRep; cases hRep
          | cons a0 r0 =>
              rw [hA] at hRep
              cases a0 with
              | erased =>
                  cases r0 with
                  | nil => cases hRep
                  | cons v r1 =>
                      cases r1 with
                      | nil => cases hRep
                      | cons msg r2 =>
                          cases r2 with
                          | cons _ _ => cases hRep
                          | nil =>
                              cases hP : calleeDecl.params.toList with
                              | nil => rw [hP] at hRep; cases hRep
                              | cons p0 pr0 =>
                                  rw [hP] at hRep
                                  cases pr0 with
                                  | nil => cases hRep
                                  | cons p1 pr1 =>
                                      cases pr1 with
                                      | nil => cases hRep
                                      | cons p2 pr2 =>
                                          cases pr2 with
                                          | cons _ _ => cases hRep
                                          | nil =>
                                              obtain ⟨_, hEnsB, hRep⟩ := bind_success hRep
                                              have hBFlags : (p1.borrow && !p2.borrow) = true := by
                                                unfold Spec.ensure at hEnsB; split at hEnsB <;> simp_all
                                              have hB1 : p1.borrow = true := (Bool.and_eq_true _ _).mp hBFlags |>.1
                                              have hB2 : p2.borrow = false := by
                                                have := (Bool.and_eq_true _ _).mp hBFlags |>.2
                                                cases hp2 : p2.borrow <;> simp_all
                                              obtain ⟨loc, hLocNeed, hRep⟩ := bind_success hRep
                                              have hLoc : msg.loc? = some loc := by
                                                unfold Spec.need at hLocNeed; split at hLocNeed <;> cases hLocNeed; assumption
                                              obtain ⟨cell, hLive, hRep⟩ := bind_success hRep
                                              cases hObj : cell.object with
                                              | string message =>
                                                  rw [hObj] at hRep
                                                  obtain ⟨retained, hRet, hRep⟩ := bind_success hRep
                                                  obtain ⟨h, hRel, hRep⟩ := bind_success hRep
                                                  simp only [pure, Except.pure, Except.ok.injEq] at hRep
                                                  have hExtArr : extArgs = #[.erased, v, msg] := by
                                                    rw [← Array.toArray_toList (xs := extArgs), hA]
                                                  have hParArr : calleeDecl.params = #[p0, p1, p2] := by
                                                    rw [← Array.toArray_toList (xs := calleeDecl.params), hP]
                                                  exact ⟨v, msg, p0, p1, p2, loc, cell, message, retained, h,
                                                    hExtArr, hParArr, hB1, hB2, hLoc, hLive, hObj, hRet, hRel, hRep.symm⟩
                                              | _ => rw [hObj] at hRep; cases hRep
              | _ => cases hRep
        obtain ⟨v, msg, first, inst, text, loc, cell, message, retained, h,
          hExtArgsEq, hParamsEq, hInstB, hTextB, hMsgLoc, hLiveMsg, hCellStr, hRetain, hRelease, rfl⟩ :=
          hRepShape
        obtain ⟨vChk, hChkCallee, hExt⟩ := bind_success hExt
        obtain ⟨_, _, hExt⟩ := bind_success hExt
        have hExtObs : (do
            let aO ← extArgs.mapM (Spec.observe st.rt.heap)
            let rO ← Spec.observe h vChk
            let ev : Spec.Event .bits32 := ⟨callee, aO, rO, st.rt.world, none⟩
            pure ({ st.rt with heap := h, world := st.rt.world, trace := st.rt.trace.push ev }, vChk)) =
            .ok (nextRt, vRet) := by
          cases hPub : (mod.metaOf callee).publicIO with
          | true =>
              simp only [hPub, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExt
              exact hExt
          | false =>
              simp only [hPub, Bool.not_false, ↓reduceIte, beq_self_eq_true, Spec.ensure,
                Bind.bind, Except.bind, pure, Except.pure] at hExt
              exact hExt
        obtain ⟨argsObs, hArgsObs, hExtObs⟩ := bind_success hExtObs
        obtain ⟨resObs, hResObs, hPairEq⟩ := bind_success hExtObs
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPairEq
        obtain ⟨hNextRtEq, hVRetEq⟩ := hPairEq
        subst vRet; subst nextRt
        -- Extract `vChk.matchesType calleeTy = true` from `Spec.checkedValue v calleeTy = .ok vChk`
        have hVChkMatches : vChk.matchesType calleeTy = true := by
          unfold Spec.checkedValue at hChkCallee
          split at hChkCallee
          · next hEv =>
              obtain ⟨_, _, hChkCallee⟩ := bind_success hChkCallee
              simp only [pure, Except.pure, Except.ok.injEq] at hChkCallee; subst vChk
              cases calleeTy <;> first | rfl | cases hEv
          · next hNotEv =>
              obtain ⟨_, hEns, hChkCallee⟩ := bind_success hChkCallee
              simp only [pure, Except.pure, Except.ok.injEq] at hChkCallee; subst vChk
              unfold Spec.ensure at hEns; split at hEns <;> simp_all
        -- The validated result lane rules out void. For erased returns
        -- we also need the default itself to have the erased representation.
        have hComp := st.compiled; rw [hBody] at hComp
        obtain ⟨calleeDecl', argCode, argKinds, restCode, hFind', hArgsComp, hRestComp, hCodeEq⟩ :=
          directCall_lowered hVal hNonempty hComp
        have hDeclEq : calleeDecl' = calleeDecl := Option.some.inj (hFind'.symm.trans hFind)
        subst calleeDecl'
        have hEmitted := st.emitted
        rw [hCodeEq, List.append_assoc] at hEmitted
        obtain ⟨argProg, afterArgs, hArgsEmit, hAfterEmit, hProgEq⟩ := split_program hEmitted
        obtain ⟨callProg, restProg, hCallEmit, hRestEmit, hAfterEq⟩ := split_program hAfterEmit
        have hCallShape : ∃ callIndex dest,
            callIndex? art.symbolic (.declaration callee) = some callIndex ∧
            findFVar? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some dest ∧
            callProg = [.call callIndex, .localSet dest] := by
          simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure] at hCallEmit
          cases hC : callIndex? art.symbolic (.declaration callee) with
          | none => simp [hC, throw] at hCallEmit
          | some callIndex =>
              cases hD : findFVar? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId with
              | none => simp [hC, hD, throw] at hCallEmit
              | some dest =>
                  simp only [hC, hD, Except.ok.injEq] at hCallEmit
                  exact ⟨callIndex, dest, rfl, rfl, hCallEmit.symm⟩
        obtain ⟨callIndex, dest, hCallIdx, hDest, rfl⟩ := hCallShape
        -- Resolve external import & signature via `ExternalImportMap` + `validateModule`
        obtain ⟨impIdx, sourceImport, hImpAt, hImpKey, hImpTypes⟩ :=
          externalImports callee calleeDecl attr hFind hExtern
        obtain ⟨rfl, ⟨types', hImpTypes', hSigOk⟩, hCallSig⟩ :=
          externalImport_at_callIndex hValidatedMod hImpAt hImpKey hCallIdx
        have hTypesEq : types' =
            { params := calleeDecl.params.map (·.type)
              result := calleeDecl.type
              isPanicCore := Spec.isPanicCore callee attr } :=
          Option.some.inj (hImpTypes'.symm.trans hImpTypes)
        subst hTypesEq
        obtain ⟨hParamKinds, hParamLen, hResKinds⟩ :=
          externalTypes_signature_params_list (ps := calleeDecl.params.toList)
            (isPanic := Spec.isPanicCore callee attr)
            (by simpa [Array.toArray_toList] using hSigOk)
        have hValOrig := st.validated; rw [hCodeEq] at hValOrig
        obtain ⟨resultKind, ky, flowRest, hResEq, hAbiCallee, hFindY, hCompatY, hRestVal, hBrSub⟩ :=
          checkInstructions_externalCall_let_labels st.nodup hArgsComp hCallSig
            (by simpa using hParamLen) hResKinds hCalleeTy hValOrig
        -- Evaluate target arguments via `directCall_eval_args_general`
        have hTargetStart : atTime (returnMachine (readInstance art init) (services.trap tgt)
            art.adapted.wasmModule hosts.env) initial st.time =
            .inr ⟨st.store, .running st.ls
              (argProg ++ ([.call callIndex, .localSet dest] ++ restProg ++ st.outer)),
              st.curLabels ++ st.restWasm⟩ := by
          simpa [hProgEq, hAfterEq, List.append_assoc] using st.targetAt
        obtain ⟨concreteArgs, boundVals, hCSLen, hBVLen, hEnvShape, hArgTrace, hAtCall⟩ :=
          directCall_eval_args_general hArgsComp hArgsEmit st.image st.emptyStack
            hRaw hBind hErasedArgs hTargetStart
        have hUniqueParams := checkedModule_declarationParams_nodup hCheckedMod hFind
        have hExtEqBV : extArgs = boundVals.toArray :=
          boundVals_eq_extArgs hBVLen hUniqueParams hEnvShape hLoad
        have hInputs : Spec.RC.Inputs calleeDecl.params.toList boundVals :=
          inputs_of_bindParams_shape hBind hBVLen hEnvShape
        have hDecoded : decodePhysicalLanes 0 sourceImport.signature.params.toList
            (concreteArgs.map fun c => physicalOfLane c.toLaneValue) =
            .ok (concreteArgs.map ConcreteValue.toLaneValue) :=
          decodeExternalArgs_general hInputs (by simpa using hParamLen)
            (fun j p t hP hT => by simpa using hParamKinds j p t hP hT) hArgTrace
        -- Match `concreteArgs` to `[.word32 Word32.zero, defaultArg, .word32 ptr]`
        have hBVList : boundVals = [.erased, v, msg] := by
          have h1 : boundVals.toArray = #[.erased, v, msg] := hExtEqBV.symm.trans hExtArgsEq
          simpa using congrArg Array.toList h1
        have hCS3 : ∃ c0 defaultArg c2, concreteArgs = [c0, defaultArg, c2] := by
          have hLen3 : concreteArgs.length = 3 := by rw [hCSLen, hParamsEq]; rfl
          match concreteArgs, hLen3 with
          | [c0, c1, c2], _ => exact ⟨c0, c1, c2, rfl⟩
        obtain ⟨c0, defaultArg, c2, hCSEq⟩ := hCS3
        have hRel0 : SpecValueRel st.am c0 .erased := by
          have h0 := hArgTrace.2 0 (by simp [hCSEq]) (by simp [hBVList])
          simpa [hCSEq, hBVList] using h0
        have hRel1 : SpecValueRel st.am defaultArg v := by
          have h1 := hArgTrace.2 1 (by simp [hCSEq]) (by simp [hBVList])
          simpa [hCSEq, hBVList] using h1
        have hRel2 : SpecValueRel st.am c2 msg := by
          have h2 := hArgTrace.2 2 (by simp [hCSEq]) (by simp [hBVList])
          simpa [hCSEq, hBVList] using h2
        have hC0Eq : c0 = .word32 Word32.zero := by cases hRel0; rfl
        subst hC0Eq
        have hMsgEq : msg = .object (.heap loc) := by
          cases msg with
          | erased => simp [Spec.Value.loc?] at hMsgLoc
          | scalar _ => simp [Spec.Value.loc?] at hMsgLoc
          | object ref =>
              cases ref with
              | tagged _ _ => simp [Spec.Value.loc?] at hMsgLoc
              | heap l => simp [Spec.Value.loc?] at hMsgLoc; subst hMsgLoc; rfl
        have hC2Ptr : ∃ ptr : Word32, c2 = .word32 ptr := by
          rw [hMsgEq] at hRel2; cases hRel2; exact ⟨_, rfl⟩
        obtain ⟨ptr, rfl⟩ := hC2Ptr
        have hReadStr : readStringPayload st.store.host.runtime.heap ptr =
            .ok (stringUtf8Bytes message) :=
          st.heapRel.heap.read_string (hMsgEq ▸ hRel2) hLiveMsg hCellStr
        -- `vChk = v`: proved directly from `hChkCallee` + `hAbiCallee` (ruling out `.void`)
        -- and `panicReturnNotCoerced` on the actual reached default `v` when `calleeTy = .erased`.
        have hVChkEqV : vChk = v := by
          unfold Spec.checkedValue at hChkCallee
          split at hChkCallee
          · next hEv =>
              have hCTyEr : calleeTy = .erased := by
                cases calleeTy with
                | erased => rfl
                | void => simp [impureTypeToAbiKind?] at hAbiCallee
                | _ => cases hEv
              obtain ⟨_, _, hChkCallee⟩ := bind_success hChkCallee
              simp only [pure, Except.pure, Except.ok.injEq] at hChkCallee
              have hVEr : v = .erased :=
                panicReturnNotCoerced v msg (hCTyEr ▸ hCalleeTy)
                  ⟨letTy, rawVals, calleeEnv, hLetTy, hRaw, hBind, hExtArgsEq ▸ hLoad⟩
              exact hChkCallee.symm.trans hVEr.symm
          · next hNotEv =>
              obtain ⟨_, _, hChkCallee⟩ := bind_success hChkCallee
              simp only [pure, Except.pure, Except.ok.injEq] at hChkCallee
              exact hChkCallee.symm
        subst vChk
        -- Now apply `panicService`.
        let operation := externalOperationOfImport callee
          { params := calleeDecl.params.map (·.type)
            result := calleeDecl.type
            isPanicCore := Spec.isPanicCore callee attr } sourceImport
        let lanes := concreteArgs.map ConcreteValue.toLaneValue
        let concreteReq := concreteExternalRequest operation resultKind lanes.toArray
        have hReqName : concreteReq.name = callee := rfl
        have hReqIsPanic : concreteReq.isPanicCore = true := hIsPanic
        have hReqArgs : concreteReq.args = #[.word32 Word32.zero, defaultArg.toLaneValue, .word32 ptr] := by
          simp [concreteReq, concreteExternalRequest, lanes, hCSEq, ConcreteValue.toLaneValue]
        obtain ⟨⟨mem, am', hCallRes, hExtAm, hHeapNew, hCursorOk⟩, hObsReport⟩ :=
          panicService.reportCall calleeDecl attr concreteReq st.store.host.runtime st.am
            st.rt.heap retained h v msg defaultArg ptr message
            hFind hExtern hIsPanic hReqIsPanic hReqArgs hReadStr st.heapRel hRel1 hRel2 hRetain hRelease
        -- Prove `st.store.host.externals = services.externals tgt` automatically.
        have hStoreExt : st.store.host.externals = services.externals tgt :=
          (returnMachine_atTime_preserves_externals art.adaptedFromSource resolved st.targetAt).trans
            initialExternals
        rw [← hStoreExt] at hCallRes
        -- Advance target machine: `.call callIndex` then `.localSet dest`
        obtain ⟨hImported, hSelected⟩ := resolvedExternalImportAt_in art.adaptedFromSource resolved
          hImpAt hImpKey hImpTypes hResEq
        let finalStore := replaceRuntime st.store
          (st.store.host.runtime.applyExternalResponse concreteReq
            { value := defaultArg.toLaneValue, heap := mem, world := st.store.host.runtime.world })
        have hArity : (importDecl sourceImport).params.length =
            (concreteArgs.map fun c => physicalOfLane c.toLaneValue).length := by
          simp [importDecl, hParamLen, hCSLen]
        have hLaneOk : (defaultArg.toLaneValue.valueType == resultKind.valueType) = true :=
          resultLane hVChkMatches hAbiCallee hRel1
        have hStepCall := externalImport_targetStep_success (hostedAtomic := hostedAtomic)
          art.adapted.wasmModule hosts.env (readReturn (readInstance art init))
          (classifyHeapTrap (viewEvents id) (services.trap tgt))
          callIndex (importDecl sourceImport) operation resultKind st.store finalStore
          { st.ls with values := (concreteArgs.map fun c => physicalOfLane c.toLaneValue).reverse }
          (concreteArgs.map fun c => physicalOfLane c.toLaneValue) [] lanes defaultArg mem
          st.store.host.runtime.world (.localSet dest :: (restProg ++ st.outer))
          (st.curLabels ++ st.restWasm) (st.time + calleeDecl.params.size)
          hImported hSelected hArity (List.append_nil _).symm hDecoded hCallRes hLaneOk
          (by simp [importDecl, hResEq]) rfl
        have hAtSet : atTime (returnMachine (readInstance art init) (services.trap tgt)
            art.adapted.wasmModule hosts.env) initial (st.time + calleeDecl.params.size + 1) =
            .inr ⟨finalStore, .running
              { st.ls with values := physicalOfLane defaultArg.toLaneValue :: st.ls.values }
              (.localSet dest :: (restProg ++ st.outer)), st.curLabels ++ st.restWasm⟩ := by
          rw [atTime_succ, hAtCall, st.emptyStack]
          simpa [returnMachine, List.append_nil] using hStepCall
        obtain ⟨nextLs, hAtAfter, hStackEmpty, ⟨nextImg⟩⟩ :=
          CodeImage.resumeEffectLocal st.image st.emptyStack hDest hExtAm (hRel1.mono hExtAm) hAtSet
        -- Advance source machine: `st.n → st.n + 1 → st.n + 2`
        let srcEvent : Spec.Event .bits32 := ⟨callee, argsObs, resObs, st.rt.world, none⟩
        let nextSpecRt : Spec.Runtime .bits32 :=
          ⟨h, st.rt.globals, st.rt.world, st.rt.trace.push srcEvent⟩
        have hAt2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 2) =
            .inr ⟨.ret v (mod.metaOf callee).resultMode,
              .bind st.sc d.fvarId letTy tail :: st.sFrames, nextSpecRt⟩ := by
          rw [Spec.atTime, hAt1]
          exact hInvokeEq _ hExtOrig
        -- Trace observation agreement: `argsObs.back? = some (.string message)`.
        have hArgsObsBack : argsObs.back? = some (.string message) := by
          rw [hExtArgsEq, Array.mapM_eq_mapM_toList] at hArgsObs
          have hMsgObs := observe_string_of_live hMsgLoc hLiveMsg hCellStr
          have hList3 : (#[Spec.Value.erased, v, msg] : Array (Spec.Value .bits32)).toList =
              [.erased, v, msg] := rfl
          rw [hList3] at hArgsObs
          cases hM3 : ([Spec.Value.erased, v, msg].mapM (Spec.observe st.rt.heap)) with
          | error _ => rw [hM3] at hArgsObs; cases hArgsObs
          | ok obsL =>
              rw [hM3] at hArgsObs
              simp only [Functor.map, Except.map, Except.ok.injEq] at hArgsObs
              subst argsObs
              simp only [List.mapM_cons, List.mapM_nil] at hM3
              obtain ⟨o0, _, hM3⟩ := bind_success hM3
              obtain ⟨r0, hR0, hM3⟩ := bind_success hM3
              simp only [pure, Except.pure, Except.ok.injEq] at hM3; subst obsL
              obtain ⟨o1, _, hR0⟩ := bind_success hR0
              obtain ⟨r1, hR1, hR0⟩ := bind_success hR0
              simp only [pure, Except.pure, Except.ok.injEq] at hR0; subst r0
              obtain ⟨o2, hO2, hR1⟩ := bind_success hR1
              obtain ⟨r2, hR2, hR1⟩ := bind_success hR1
              simp only [pure, Except.pure, Except.ok.injEq] at hR2; subst r2
              simp only [pure, Except.pure, Except.ok.injEq] at hR1; subst r1
              have hO2Eq : o2 = .string message := Except.ok.inj (hO2.symm.trans hMsgObs)
              subst hO2Eq
              rfl
        have hSrcPub : Spec.isPublic mod srcEvent = true := by
          simp [Spec.isPublic, srcEvent, hFind, hExtern, hIsPanic]
        have hSrcObs : observed mod srcEvent = .report message := by
          simp [observed, srcEvent, hFind, hExtern, hIsPanic, hArgsObsBack]
        have hTraceNext : TraceRel Eq
            (finalStore.host.runtime.trace.filterMap (services.observe tgt))
            (publicObservedTrace mod nextSpecRt.trace) := by
          change TraceRel Eq ((st.store.host.runtime.trace.push
            (concreteReq.event st.store.host.runtime.heap st.store.host.runtime.world
              defaultArg.toLaneValue st.store.host.runtime.world)).filterMap
            (services.observe tgt)) (publicObservedTrace mod (st.rt.trace.push srcEvent))
          exact traceRel_pushObserved st.traceRel (by
            rw [hSrcPub, ite_eq_left rfl, hSrcObs]; exact hObsReport)
        -- Dispatch `Spec.continueLet` (`st.n + 2 → st.n + 3`): either `.ok v` → `.next`,
        -- or failed narrowing `.error .invalid` → `.sourceFaultAfter`.
        obtain ⟨hLetNotVoid, hLetErCompat⟩ := extern_let_type_compat_of_lowered
          st.lowered st.declCode (hBody ▸ st.bodySub) hVal hFind hExtern hLetTy hCalleeTy hAbiCallee
        rcases checkedValue_let_eq_or_fault hVChkMatches hLetNotVoid hLetErCompat with hChkLet | hChkFault
        · have hAt3 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 3) =
              .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, nextSpecRt⟩ := by
            rw [Spec.atTime, hAt2]
            simp [Spec.step, Spec.advance, Spec.continueLet, hChkLet, Spec.boundScope,
              Bind.bind, Except.bind, pure, Except.pure]
          -- Hidden world, CacheView, WithinBudget, PersistentPreserved, KindSound, Hygiene
          have hHiddenNext := hiddenWorld_push_visible
            (obs := services.observe tgt) (initWorld := init.world)
            (newWorld := st.store.host.runtime.world)
            (tr := st.store.host.runtime.trace)
            (eNew := concreteReq.event st.store.host.runtime.heap st.store.host.runtime.world
              defaultArg.toLaneValue st.store.host.runtime.world)
            rfl ⟨.report message, hObsReport⟩
          have hCachesNext : InstanceImage art init am' nextSpecRt.globals finalStore :=
            st.cachesRel.frame_external hExtAm concreteReq
              { value := defaultArg.toLaneValue, heap := mem, world := st.store.host.runtime.world }
          have hPersStep : PersistentPreserved st.rt.heap h :=
            persistentPreserved_trans (persistentPreserved_retains hRetain)
              (persistentPreserved_release hRelease)
          have hChargeNext : budgetGuard → WithinBudget init.state.mem input.rt →
              WithinBudget finalStore.host.runtime.heap nextSpecRt := by
            intro hG hW0
            change WithinBudget mem ⟨h, st.rt.globals, st.rt.world, st.rt.trace.push srcEvent⟩
            rcases hCursorOk with hCurLe | hWithinCh
            · have hOldB := st.chargeKeep hG hW0
              have hHB := (heapBytes_release hRelease).trans (heapBytes_retains hRetain)
              unfold WithinBudget at hOldB ⊢
              simp only [traceBytes_push, hHB]
              omega
            · exact WithinCharge.budget hWithinCh
          have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
              ValueMatchesKind k' v := by
            intro k' hk'; rw [hFindY] at hk'; cases hk'
            exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp
              (valueMatchesKind_of_matchesType hAbiCallee hVChkMatches)
          obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
          obtain ⟨_, g', _, _, hChkRest⟩ := check_let_tail_dc' hChk0
          have hHyg0 := st.hygiene; rw [hBody] at hHyg0
          simp only [ImpureHygiene.codeBinders] at hHyg0
          obtain ⟨hFreshD, hTailHyg⟩ := binderNamesUnique_let_step hHyg0
          have hEnvExtD : EnvExtends st.sc.env (Spec.boundScope st.sc d.fvarId v).env :=
            EnvExtends.cons_fresh fun p hp => hFreshD p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
          exact ⟨.next
            { st with
              n := st.n + 3
              time := st.time + calleeDecl.params.size + 2
              sc := Spec.boundScope st.sc d.fvarId v
              body := tail
              rt := nextSpecRt
              am := am'
              store := finalStore
              ls := nextLs
              code := restCode
              prog := restProg
              curFlow := flowRest
              bodySub := .letTail (hBody ▸ st.bodySub)
              checkCode := ⟨g', hChkRest⟩
              compiled := hRestComp
              emitted := hRestEmit
              validated := hRestVal
              image := nextImg
              emptyStack := hStackEmpty
              kindSound := KindSound.bind st.kindSound hValKy
              hygiene := by simpa [Spec.boundScope] using hTailHyg
              labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv hEnvExtD
              stackRel := st.stackRel.mono customFrameMono hExtAm
              sourceAt := hAt3
              traceRel := hTraceNext
              worldEq := st.worldEq
              hiddenWorld := hHiddenNext
              cachesRel := hCachesNext
              genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans hPersStep hP)
              amExt := st.amExt.trans hExtAm
              heapRel := hHeapNew
              descriptors := st.descriptors
              ready := rfl
              chargeKeep := hChargeNext
              targetAt := hAtAfter }
            (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
        · have hFault3 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
              (Spec.start mod entry input.args input.rt) (st.n + 3) =
              .inl (.goesWrong nextSpecRt.trace) := by
            rw [Spec.atTime, hAt2]
            simp [Spec.step, Spec.advance, Spec.continueLet, hChkFault, Bind.bind, Except.bind]
          exact ⟨.sourceFaultAfter (st.n + 3) nextSpecRt.trace hFault3
            (st.time + calleeDecl.params.size + 2) _ hAtAfter hTraceNext⟩
  · exact ⟨.sourceFault faultN st.rt.trace hFault rfl⟩

private theorem named_dispatch_args
    {m : Spec.Module} {sc : Spec.Scope .bits32} {callee : Name} {args : Array Spec.Arg}
    {decl : Spec.Decl} {rawVals extArgs : Array (Spec.Value .bits32)} {env : Spec.Env .bits32}
    (named : Spec.RC.NamedArguments m sc callee args)
    (found : m.program.findDecl? callee = some decl)
    (raw : args.mapM sc.arg = .ok rawVals)
    (bound : Spec.bindParams [] decl.params rawVals = .ok env)
    (unique : (decl.params.toList.map fun p => p.fvarId.name).Nodup)
    (load : decl.params.mapM (fun p => Spec.need (env.lookup p.fvarId)) = .ok extArgs) :
    extArgs = rawVals := by
  rcases named with ⟨namedDecl, namedVals, used, tier, namedFound, mapped, passed⟩
  have declEq : namedDecl = decl := Option.some.inj (namedFound.symm.trans found)
  subst namedDecl
  have valsEq : namedVals = rawVals := Except.ok.inj (mapped.symm.trans raw)
  subst namedVals
  have edge := passed.edge (r := ({} : Spec.Roots))
  rcases edge.1 with inputs | ⟨_, mismatch⟩
  · have uniqueIds : (decl.params.toList.map fun p => p.fvarId).Nodup := by
      rw [show decl.params.toList.map (fun p => p.fvarId.name) =
        (decl.params.toList.map (·.fvarId)).map FVarId.name by simp [List.map_map]] at unique
      exact List.Nodup.of_map FVarId.name unique
    have boundCanonical := inputs.bind
    have envEq : env = (Spec.RC.pairs decl.params.toList rawVals.toList).reverse :=
      Except.ok.inj (bound.symm.trans boundCanonical)
    have dispatch : decl.params.mapM
        (fun p => Spec.need ((Spec.RC.pairs decl.params.toList rawVals.toList).reverse.lookup p.fvarId)) =
        .ok rawVals := inputs.dispatch uniqueIds
    have sameLoad : decl.params.mapM (fun p => Spec.need (env.lookup p.fvarId)) = .ok rawVals := by
      rw [envEq]
      exact dispatch
    exact (Except.ok.inj (sameLoad.symm.trans load)).symm
  · have failed := mismatch.bindAt (env := [])
    rw [failed] at bound
    contradiction

/-! ## Ordinary external and primitive calls -/

set_option maxHeartbeats 1600000 in
/-- Match pre-call faults, host refusal or panic, a reached resource limit,
and successful imports. A successful import can still be followed by a
source binding fault. In that case preserve the post-call observation. -/
theorem ordinary_externalCall_outcome {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (customFrameMono :
      ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (ctxExt : HostedExternalCallContext mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial reuse)
    (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
      CustomFrame budgetGuard input init am0 initial reuse)
    (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
    (calleeDecl : Spec.Decl) (attr : ExternAttrData)
    (hBody : st.body = .let d tail) (hVal : d.value = .fap callee args)
    (hNonempty : args.isEmpty = false)
    (hFind : mod.program.findDecl? callee = some calleeDecl)
    (hExtern : calleeDecl.value = .extern attr)
    (hNotPanic : Spec.isPanicCore callee attr = false) :
    Nonempty (GeneralStepOutcome st) := by
  have hValidatedMod := adapt_source_valid art.adaptedFromSource
  have hCheckedMod := (accepted_start accepted).1
  have hSrcAt := st.sourceAt; rw [hBody] at hSrcAt
  rcases external_preInvoke_or_fault hSrcAt hVal hNonempty hFind hExtern with
    ⟨letTy, rawVals, calleeEnv, calleeTy, extArgs, hLetTy, hRaw, hRawNonempty,
      hBind, hCalleeTy, hReg, hLoad, hAt1, hInvokeEq⟩ | ⟨faultN, hFault⟩
  · -- Lowering, emission, validation, external import resolution, and argument evaluation
    have hComp := st.compiled; rw [hBody] at hComp
    obtain ⟨calleeDecl', argCode, argKinds, restCode, hFind', hArgsComp, hRestComp, hCodeEq⟩ :=
      directCall_lowered hVal hNonempty hComp
    have hDeclEq : calleeDecl' = calleeDecl := Option.some.inj (hFind'.symm.trans hFind)
    subst calleeDecl'
    have hEmitted := st.emitted
    rw [hCodeEq, List.append_assoc] at hEmitted
    obtain ⟨argProg, afterArgs, hArgsEmit, hAfterEmit, hProgEq⟩ := split_program hEmitted
    obtain ⟨callProg, restProg, hCallEmit, hRestEmit, hAfterEq⟩ := split_program hAfterEmit
    have hCallShape : ∃ callIndex dest,
        callIndex? art.symbolic (.declaration callee) = some callIndex ∧
        findFVar? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some dest ∧
        callProg = [.call callIndex, .localSet dest] := by
      simp only [instructions, instruction, Bind.bind, Except.bind, pure, Except.pure] at hCallEmit
      cases hC : callIndex? art.symbolic (.declaration callee) with
      | none => simp [hC, throw] at hCallEmit
      | some callIndex =>
          cases hD : findFVar? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId with
          | none => simp [hC, hD, throw] at hCallEmit
          | some dest =>
              simp only [hC, hD, Except.ok.injEq] at hCallEmit
              exact ⟨callIndex, dest, rfl, rfl, hCallEmit.symm⟩
    obtain ⟨callIndex, dest, hCallIdx, hDest, rfl⟩ := hCallShape
    obtain ⟨impIdx, sourceImport, hImpAt, hImpKey, hImpTypes⟩ :=
      ctxExt.externalImports callee calleeDecl attr hFind hExtern
    obtain ⟨rfl, ⟨types', hImpTypes', hSigOk⟩, hCallSig⟩ :=
      externalImport_at_callIndex hValidatedMod hImpAt hImpKey hCallIdx
    have hTypesEq : types' =
        { params := calleeDecl.params.map (·.type)
          result := calleeDecl.type
          isPanicCore := Spec.isPanicCore callee attr } :=
      Option.some.inj (hImpTypes'.symm.trans hImpTypes)
    subst hTypesEq
    obtain ⟨hParamKinds, hParamLen, hResKinds⟩ :=
      externalTypes_signature_params_list (ps := calleeDecl.params.toList)
        (isPanic := Spec.isPanicCore callee attr)
        (by simpa [Array.toArray_toList] using hSigOk)
    have hValOrig := st.validated; rw [hCodeEq] at hValOrig
    obtain ⟨resultKind, ky, flowRest, hResEq, hAbiCallee, hFindY, hCompatY, hRestVal, hBrSub⟩ :=
      checkInstructions_externalCall_let_labels st.nodup hArgsComp hCallSig
        (by simpa using hParamLen) hResKinds hCalleeTy hValOrig
    have hTargetStart : atTime (returnMachine (readInstance art init) (services.trap tgt)
        art.adapted.wasmModule hosts.env) initial st.time =
        .inr ⟨st.store, .running st.ls
          (argProg ++ ([.call callIndex, .localSet dest] ++ restProg ++ st.outer)),
          st.curLabels ++ st.restWasm⟩ := by
      simpa [hProgEq, hAfterEq, List.append_assoc] using st.targetAt
    have hRep := checked_representation accepted ctxExt.entryArgs ctxExt.initialOwned admissible
      (hBody ▸ st.sourceAt)
    have hErasedArgs : ∀ (i : Nat) p a, calleeDecl.params[i]? = some p → args[i]? = some a →
        ImpureType.ofExpr? p.type = some .erased → st.sc.arg a = .ok .erased := by
      intro i p a hp ha he
      simp only [Spec.RC.Represented, Spec.RC.bindingCheck, Spec.RC.KeptProducer,
        Option.getD_some, hVal] at hRep
      exact named_erased_argument hRep.1 hFind hp ha he
    obtain ⟨concreteArgs, boundVals, hCSLen, hBVLen, hEnvShape, hArgTrace, hAtCall⟩ :=
      directCall_eval_args_general hArgsComp hArgsEmit st.image st.emptyStack
        hRaw hBind hErasedArgs hTargetStart
    have hUniqueParams := checkedModule_declarationParams_nodup hCheckedMod hFind
    have hExtEqBV : extArgs = boundVals.toArray :=
      boundVals_eq_extArgs hBVLen hUniqueParams hEnvShape hLoad
    have hInputs : Spec.RC.Inputs calleeDecl.params.toList boundVals :=
      inputs_of_bindParams_shape hBind hBVLen hEnvShape
    have hDecoded : decodePhysicalLanes 0 sourceImport.signature.params.toList
        (concreteArgs.map fun c => physicalOfLane c.toLaneValue) =
        .ok (concreteArgs.map ConcreteValue.toLaneValue) :=
      decodeExternalArgs_general hInputs (by simpa using hParamLen)
        (fun j p t hP hT => by simpa using hParamKinds j p t hP hT) hArgTrace
    -- Construct the exact source request `q` and prove `q.wellFormed mod`
    let q : Spec.Request .bits32 :=
      ⟨callee, calleeDecl.params, calleeTy, extArgs, (mod.metaOf callee).publicIO,
        attr, (mod.metaOf callee).resultMode⟩
    have hQBind : Spec.bindParams [] q.params q.args = .ok calleeEnv := by
      change Spec.bindParams [] calleeDecl.params extArgs = .ok calleeEnv
      rw [hExtEqBV, hEnvShape]
      exact hInputs.bind (ps := calleeDecl.params) (vs := boundVals.toArray)
    have hQWell : q.wellFormed mod :=
      ⟨hNotPanic, calleeDecl, hFind, hExtern, rfl, hCalleeTy, rfl, rfl, calleeEnv, hQBind⟩
    have hQLen : q.params.size = q.args.size := by
      change calleeDecl.params.size = extArgs.size
      rw [hExtEqBV]; simpa using hBVLen.symm
    -- The bound arguments coincide with the actual arguments. This makes
    -- the call state covered by source preservation also for non-returning hosts.
    have named : Spec.RC.NamedArguments mod st.sc callee args := by
      simp only [Spec.RC.Represented, Spec.RC.bindingCheck, Spec.RC.KeptProducer,
        Option.getD_some, hVal] at hRep
      exact hRep.1
    have hExtRaw := named_dispatch_args named hFind hRaw hBind hUniqueParams hLoad
    have checked := checkedExternal_of_accepted accepted ctxExt.entryArgs ctxExt.initialOwned
      admissible hSrcAt hVal hFind hExtern
    have rule : Spec.HostRule mod q :=
      ⟨hReg, by simpa only [q, hExtRaw] using hRawNonempty,
       ⟨rfl, calleeDecl, hFind, hExtern, rfl, hCalleeTy, rfl, rfl, calleeEnv, hQBind, hLoad⟩,
       hNotPanic, checked.2.2 _ hCalleeTy⟩
    have reached := hAt1
    rw [← hExtRaw] at reached
    obtain ⟨_, _, g, pres, _⟩ := Spec.tier1_preservation accepted ctxExt.entryArgs
      ctxExt.initialOwned admissible (Spec.stickyRcPolicy .bits32)
    obtain ⟨hOwns, hClosed⟩ := pres.externalCall (q := q) reached rule
    have fields : LiveFields st.rt.heap := ctxExt.fields _ q _ _ reached rule
    let amLive := restrictAddrMapToLive st.rt.heap st.am
    have hArgTraceQ : TraceRel (SpecValueRel st.am) concreteArgs.toArray q.args := by
      change TraceRel (SpecValueRel st.am) concreteArgs.toArray extArgs
      rw [hExtEqBV]; exact hArgTrace
    obtain ⟨hLiveHeap, hLiveArgs⟩ := liveMapped_restrict_args_in hQLen hOwns fields st.heapRel hArgTraceQ
    -- Prepare resolved external import facts & store externals
    obtain ⟨hImported, hSelected⟩ := resolvedExternalImportAt_in art.adaptedFromSource resolved
      hImpAt hImpKey hImpTypes hResEq
    have hStoreExt : st.store.host.externals = services.externals tgt :=
      (returnMachine_atTime_preserves_externals art.adaptedFromSource resolved st.targetAt).trans
        ctxExt.initialExternals
    let operation := externalOperationOfImport callee
      { params := calleeDecl.params.map (·.type)
        result := calleeDecl.type
        isPanicCore := Spec.isPanicCore callee attr } sourceImport
    let lanes := concreteArgs.map ConcreteValue.toLaneValue
    let concreteReq := concreteExternalRequest operation resultKind lanes.toArray
    have hReqNotPanic : concreteReq.isPanicCore = false := hNotPanic
    have hArity : (importDecl sourceImport).params.length =
        (concreteArgs.map fun c => physicalOfLane c.toLaneValue).length := by
      simp [importDecl, hParamLen, hCSLen]
    have hReqArgsRT : concreteReq.args.map ConcreteValue.ofLaneValue = concreteArgs.toArray := by
      change (lanes.toArray.map ConcreteValue.ofLaneValue) = concreteArgs.toArray
      exact concrete_roundtrip concreteArgs
    -- Case split on the source oracle reply `oracle q st.rt.heap st.rt.world`.
    have hRelReply := ctxExt.oracleRel q st.rt.heap st.store.host.runtime.heap amLive
      concreteArgs.toArray st.rt.world hQWell hLiveHeap hLiveArgs
    cases hSrcReply : oracle q st.rt.heap st.rt.world with
    | refuse reason =>
        rw [hSrcReply] at hRelReply
        have hTgtRefuse : tgt concreteReq.name (concreteReq.args.map ConcreteValue.ofLaneValue)
            st.store.host.runtime.heap st.store.host.runtime.world = .refuse reason := by
          change tgt callee _ _ _ = _
          rw [hReqArgsRT, st.worldEq]; exact hRelReply
        obtain ⟨err, hErrCall, hErrClass⟩ :=
          ctxExt.ordinaryService.refuse calleeDecl attr concreteReq st.store.host.runtime reason
            hFind hExtern hNotPanic hReqNotPanic hTgtRefuse
        rw [← hStoreExt] at hErrCall
        obtain ⟨failedStore, _, hTgtStep, hFailStored, hRtPres⟩ :=
          externalImport_oracle_error_atTime_in (cache := readInstance art init)
            (trap := services.trap tgt) (below := [])
            art.adaptedFromSource resolved hImpAt hImpKey hImpTypes hResEq
            hArity (List.append_nil _).symm hDecoded err hErrCall hAtCall
        have hClassified := hErrClass (st.time + calleeDecl.params.size) failedStore hRtPres hFailStored
        rw [hClassified] at hTgtStep
        have hSrcFail : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 2) =
            .inl (.definedFail st.rt.trace st.rt.world (.externalRefusal callee reason)) := by
          rw [Spec.atTime, hAt1]
          have hExtErr : Spec.external oracle q st.rt =
              .error (.failure (.externalRefusal callee reason)) := by
            unfold Spec.external
            simp [q, hNotPanic, hSrcReply, throw, throwThe, MonadExceptOf.throw,
              Bind.bind, Except.bind, pure, Except.pure]
          exact hInvokeEq _ hExtErr
        rw [st.worldEq] at hTgtStep
        exact ⟨.definedFail (st.n + 2) (st.time + calleeDecl.params.size + 1)
          st.rt.trace st.rt.world (.externalRefusal callee reason) st.store.host.runtime.trace
          hSrcFail st.traceRel hTgtStep⟩
    | panic message =>
        rw [hSrcReply] at hRelReply
        have hTgtPanic : tgt concreteReq.name (concreteReq.args.map ConcreteValue.ofLaneValue)
            st.store.host.runtime.heap st.store.host.runtime.world = .panic message := by
          change tgt callee _ _ _ = _
          rw [hReqArgsRT, st.worldEq]; exact hRelReply
        obtain ⟨err, hErrCall, hErrClass⟩ :=
          ctxExt.ordinaryService.panic calleeDecl attr concreteReq st.store.host.runtime message
            hFind hExtern hNotPanic hReqNotPanic hTgtPanic
        rw [← hStoreExt] at hErrCall
        obtain ⟨failedStore, _, hTgtStep, hFailStored, hRtPres⟩ :=
          externalImport_oracle_error_atTime_in (cache := readInstance art init)
            (trap := services.trap tgt) (below := [])
            art.adaptedFromSource resolved hImpAt hImpKey hImpTypes hResEq
            hArity (List.append_nil _).symm hDecoded err hErrCall hAtCall
        have hClassified := hErrClass (st.time + calleeDecl.params.size) failedStore hRtPres hFailStored
        rw [hClassified] at hTgtStep
        have hSrcFail : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
            (Spec.start mod entry input.args input.rt) (st.n + 2) =
            .inl (.definedFail st.rt.trace st.rt.world (.panic message)) := by
          rw [Spec.atTime, hAt1]
          have hExtErr : Spec.external oracle q st.rt =
              .error (.failure (.panic message)) := by
            unfold Spec.external
            simp [q, hNotPanic, hSrcReply, throw, throwThe, MonadExceptOf.throw,
              Bind.bind, Except.bind, pure, Except.pure]
          exact hInvokeEq _ hExtErr
        rw [st.worldEq] at hTgtStep
        exact ⟨.definedFail (st.n + 2) (st.time + calleeDecl.params.size + 1)
          st.rt.trace st.rt.world (.panic message) st.store.host.runtime.trace
          hSrcFail st.traceRel hTgtStep⟩
    | ok v h world report =>
        -- Extract `LeafPost` from `admissible.preserves`.
        have hPost := admissible.preserves st.rt _ q (g (st.n + 1)).slots hQWell hOwns hClosed
          v h world report hSrcReply
        -- `Spec.checkedValue v calleeTy = .ok v` even if `calleeTy = .erased`.
        have hChkCallee : Spec.checkedValue v calleeTy = .ok v := by
          unfold Spec.checkedValue
          split
          · next hEv =>
              have hCTyEr : calleeTy = .erased := by
                cases calleeTy with
                | erased => rfl
                | void => simp [impureTypeToAbiKind?] at hAbiCallee
                | _ => cases hEv
              have hVEr : v = .erased := by
                have hM := hPost.typed
                rw [show q.result = .erased from hCTyEr] at hM
                cases v with
                | erased => rfl
                | scalar s => cases s <;> cases hM
                | object ref => cases ref <;> cases hM
              subst hVEr
              simp [Spec.ensure, Spec.Value.loc?, Spec.Value.matchesType, ImpureType.isObjectField,
                Bind.bind, Except.bind, pure, Except.pure]; rfl
          · next hNotEv =>
              have hM : v.matchesType calleeTy = true := hPost.typed
              simp [Spec.ensure, hM, Bind.bind, Except.bind, pure, Except.pure]
        have hMonoDec : decide (st.rt.heap.size ≤ h.size) = true := decide_eq_true hPost.monotone
        have hArgsObsExt : ∀ res, q.args.mapM (Spec.observe st.rt.heap) = res →
            extArgs.mapM (Spec.observe st.rt.heap) = res := fun _ h => h
        -- Check `observe` on args and result: if either fails with `.invalid`, immediate `.sourceFault`.
        cases hArgsObs : q.args.mapM (Spec.observe st.rt.heap) with
        | error err =>
            cases err with
            | failure why =>
                exact False.elim (noFail_arrayMapM (noFail_observe st.rt.heap) q.args why hArgsObs)
            | invalid =>
                have hExtErr : Spec.external oracle q st.rt = .error .invalid := by
                  unfold Spec.external
                  simp only [q, hNotPanic, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
                    pure, Except.pure]
                  rw [hSrcReply]
                  simp only [hChkCallee, Spec.ensure, hMonoDec, ↓reduceIte]
                  by_cases hPub : (mod.metaOf callee).publicIO = true
                  · simp only [hPub, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    rw [hArgsObsExt _ hArgsObs]
                  · have hPubF : (mod.metaOf callee).publicIO = false := by
                      cases hp : (mod.metaOf callee).publicIO <;> simp_all
                    have hWStay : world = st.rt.world := hPost.privateWorld (by simp [q, hPubF])
                    simp only [hPubF, Bool.not_false, ↓reduceIte, hWStay, beq_self_eq_true]
                    rw [hArgsObsExt _ hArgsObs]
                have hWrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                    (Spec.start mod entry input.args input.rt) (st.n + 2) =
                    .inl (.goesWrong st.rt.trace) := by
                  rw [Spec.atTime, hAt1]
                  exact hInvokeEq _ hExtErr
                exact ⟨.sourceFault (st.n + 2) st.rt.trace hWrong rfl⟩
        | ok xs =>
            cases hResObs : Spec.observe h v with
            | error err =>
                cases err with
                | failure why => exact False.elim (noFail_observe h v why hResObs)
                | invalid =>
                    have hExtErr : Spec.external oracle q st.rt = .error .invalid := by
                      unfold Spec.external
                      simp only [q, hNotPanic, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
                        pure, Except.pure]
                      rw [hSrcReply]
                      simp only [hChkCallee, Spec.ensure, hMonoDec, ↓reduceIte]
                      by_cases hPub : (mod.metaOf callee).publicIO = true
                      · simp only [hPub, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        rw [hArgsObsExt _ hArgsObs]; dsimp only; rw [hResObs]
                      · have hPubF : (mod.metaOf callee).publicIO = false := by
                          cases hp : (mod.metaOf callee).publicIO <;> simp_all
                        have hWStay : world = st.rt.world := hPost.privateWorld (by simp [q, hPubF])
                        simp only [hPubF, Bool.not_false, ↓reduceIte, hWStay, beq_self_eq_true]
                        rw [hArgsObsExt _ hArgsObs]; dsimp only; rw [hResObs]
                    have hWrong : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        (Spec.start mod entry input.args input.rt) (st.n + 2) =
                        .inl (.goesWrong st.rt.trace) := by
                      rw [Spec.atTime, hAt1]
                      exact hInvokeEq _ hExtErr
                    exact ⟨.sourceFault (st.n + 2) st.rt.trace hWrong rfl⟩
            | ok r =>
                -- Both `observe` calls succeeded. The source reaches `st.n + 2` with `nextSpecRt`.
                let srcEvent : Spec.Event .bits32 := ⟨callee, xs, r, world, report⟩
                let nextSpecRt : Spec.Runtime .bits32 :=
                  ⟨h, st.rt.globals, world, st.rt.trace.push srcEvent⟩
                have hExtOk : Spec.external oracle q st.rt = .ok (nextSpecRt, v) := by
                  unfold Spec.external
                  simp only [q, hNotPanic, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
                    pure, Except.pure]
                  rw [hSrcReply]
                  simp only [hChkCallee, Spec.ensure, hMonoDec, ↓reduceIte]
                  by_cases hPub : (mod.metaOf callee).publicIO = true
                  · simp only [hPub, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    rw [hArgsObsExt _ hArgsObs]; dsimp only; rw [hResObs]
                  · have hPubF : (mod.metaOf callee).publicIO = false := by
                      cases hp : (mod.metaOf callee).publicIO <;> simp_all
                    have hWStay : world = st.rt.world := hPost.privateWorld (by simp [q, hPubF])
                    simp only [hPubF, Bool.not_false, ↓reduceIte, hWStay, beq_self_eq_true,
                      nextSpecRt, srcEvent]
                    rw [hArgsObsExt _ hArgsObs]; dsimp only; rw [hResObs]
                have hAt2 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                    (Spec.start mod entry input.args input.rt) (st.n + 2) =
                    .inr ⟨.ret v (mod.metaOf callee).resultMode,
                      .bind st.sc d.fvarId letTy tail :: st.sFrames, nextSpecRt⟩ := by
                  rw [Spec.atTime, hAt1]
                  exact hInvokeEq _ hExtOk
                -- Now split on `OracleRel`'s two arms: target `.exhausted` vs target `.ok`.
                rw [hSrcReply] at hRelReply
                rcases hRelReply with ⟨witness, hTgtExh⟩ |
                    ⟨c, mem, amLive', obs, hTgtOk, _, hExtLive, hPresLive, hValLive, hSeen⟩
                · -- Arm 1: Target oracle exhausted → `.exhaustion` with `ValidCut` + `hNoRoom`.
                  have hTgtExh' : tgt concreteReq.name (concreteReq.args.map ConcreteValue.ofLaneValue)
                      st.store.host.runtime.heap st.store.host.runtime.world = .exhausted witness := by
                    change tgt callee _ _ _ = _
                    rw [hReqArgsRT, st.worldEq]; exact hTgtExh
                  obtain ⟨err, hErrCall, hErrClass⟩ :=
                    ctxExt.ordinaryService.exhausted calleeDecl attr concreteReq
                      st.store.host.runtime witness hFind hExtern hNotPanic hReqNotPanic hTgtExh'
                  rw [← hStoreExt] at hErrCall
                  obtain ⟨trapStore, msgTrap, hExecTrap, hFailStored, hRtPres⟩ :=
                    externalImport_execOne_error art.adapted.wasmModule hosts.env callIndex
                      (importDecl sourceImport) operation resultKind st.store
                      { st.ls with values := (concreteArgs.map fun c => physicalOfLane c.toLaneValue).reverse }
                      (concreteArgs.map fun c => physicalOfLane c.toLaneValue) [] lanes err
                      hImported hSelected hArity (List.append_nil _).symm
                      (show decodePhysicalLanes 0 operation.signature.params.toList
                        (concreteArgs.map fun c => physicalOfLane c.toLaneValue) = .ok lanes from hDecoded)
                      hErrCall
                  let failAt := st.time + calleeDecl.params.size
                  let ev := { witness with stepIndex := failAt }
                  have hClassified := hErrClass failAt trapStore hRtPres hFailStored
                  let stCall : StructuredWasmState Host :=
                    ⟨st.store, .running
                      { st.ls with values := (concreteArgs.map fun c => physicalOfLane c.toLaneValue).reverse }
                      ([.call callIndex, .localSet dest] ++ restProg ++ st.outer),
                      st.curLabels ++ st.restWasm⟩
                  have hPathCall : FinitePath (StructuredWasmStep art.adapted.wasmModule hosts.env)
                      failAt initial stCall :=
                    finitePath_of_atTime_returnMachine hAtCall
                  let cut : ValidCut (classifyHeapTrap (viewEvents id) (services.trap tgt))
                      art.adapted.wasmModule hosts.env initial failAt := {
                    state := stCall
                    path := hPathCall
                    locals := { st.ls with values := (concreteArgs.map fun c => physicalOfLane c.toLaneValue).reverse }
                    id := callIndex
                    rest := .localSet dest :: (restProg ++ st.outer)
                    control := rfl
                    imp := importDecl sourceImport
                    imported := hImported
                    trapStore := trapStore
                    message := msgTrap
                    failed := hExecTrap }
                  have hStop : atTime (returnMachine (readInstance art init) (services.trap tgt)
                      art.adapted.wasmModule hosts.env) initial (failAt + 1) =
                      .inl (.exhausted st.store.host.runtime.trace st.store.host.runtime.world ev) := by
                    rw [atTime_succ, hAtCall]
                    simp [returnMachine, targetStepWithTerminal, hImported, hExecTrap, hClassified, ev]
                  refine ⟨.exhaustion failAt ev cut ?_ rfl hClassified ⟨stCall, hAtCall⟩ hStop⟩
                  -- Discharge `hNoRoom` from `budgetGuard → Frugal` + `WithinBudget` + `hSmall (st.n + 2)`.
                  intro hGuard hWithin0 hSmall
                  have hFrugal := ctxExt.frugalOfGuard hGuard
                  have hBudget := st.chargeKeep hGuard hWithin0
                  have hFits := hSmall (st.n + 2) _ hAt2
                  have hTop : heapBase + floorBytes ≤ wordModulus := by decide
                  have hRoom : st.store.host.runtime.heap.heapCursor + heapBytes h +
                      requestBytes st.rt.heap q ≤ wordModulus + heapBytes st.rt.heap := by
                    have hFits' : heapBytes h + (traceBytes st.rt.trace + reservedBytes callee xs) ≤ floorBytes := by
                      simpa [nextSpecRt, srcEvent, traceBytes_push] using hFits
                    have hReqB : requestBytes st.rt.heap q = reservedBytes callee xs := by
                      simp [requestBytes, hArgsObs, q]
                    rw [hReqB]
                    unfold WithinBudget at hBudget
                    omega
                  exact (hFrugal q st.rt.heap st.store.host.runtime.heap amLive
                    concreteArgs.toArray st.rt.world hQWell hLiveHeap hLiveArgs).1
                    v h world report hSrcReply hRoom witness hTgtExh
                · -- Arm 2: Target oracle `.ok` → `.next`.
                  have hTgtOk' : tgt concreteReq.name (concreteReq.args.map ConcreteValue.ofLaneValue)
                      st.store.host.runtime.heap st.store.host.runtime.world =
                      .ok c mem world obs := by
                    change tgt callee _ _ _ = _
                    rw [hReqArgsRT, st.worldEq]; exact hTgtOk
                  obtain ⟨hCallRes, hObsEq⟩ :=
                    ctxExt.ordinaryService.ok calleeDecl attr concreteReq st.store.host.runtime
                      c mem world obs hFind hExtern hNotPanic hReqNotPanic hTgtOk'
                  rw [← hStoreExt] at hCallRes
                  -- Advance target machine: `.call callIndex` then `.localSet dest`
                  let finalStore := replaceRuntime st.store
                    (st.store.host.runtime.applyExternalResponse concreteReq
                      { value := c.toLaneValue, heap := mem, world })
                  have hLaneOk : (c.toLaneValue.valueType == resultKind.valueType) = true :=
                    resultLane hPost.typed hAbiCallee hValLive
                  have hStepCall := externalImport_targetStep_success (hostedAtomic := hostedAtomic)
                    art.adapted.wasmModule hosts.env (readReturn (readInstance art init))
                    (classifyHeapTrap (viewEvents id) (services.trap tgt))
                    callIndex (importDecl sourceImport) operation resultKind st.store finalStore
                    { st.ls with values := (concreteArgs.map fun c => physicalOfLane c.toLaneValue).reverse }
                    (concreteArgs.map fun c => physicalOfLane c.toLaneValue) [] lanes c mem world
                    (.localSet dest :: (restProg ++ st.outer))
                    (st.curLabels ++ st.restWasm) (st.time + calleeDecl.params.size)
                    hImported hSelected hArity (List.append_nil _).symm hDecoded hCallRes hLaneOk
                    (by simp [importDecl, hResEq]) rfl
                  have hAtSet : atTime (returnMachine (readInstance art init) (services.trap tgt)
                      art.adapted.wasmModule hosts.env) initial (st.time + calleeDecl.params.size + 1) =
                      .inr ⟨finalStore, .running
                        { st.ls with values := physicalOfLane c.toLaneValue :: st.ls.values }
                        (.localSet dest :: (restProg ++ st.outer)), st.curLabels ++ st.restWasm⟩ := by
                    rw [atTime_succ, hAtCall, st.emptyStack]
                    simpa [returnMachine, List.append_nil] using hStepCall
                  -- Merge live map `amLive'` back over `st.am` (preserving `MemRel reuse`).
                  obtain ⟨hExtAm, hHeapNew, hValNew⟩ :=
                    liveMapped_post_merge_in hQLen hOwns fields hPost st.heapRel hExtLive hPresLive hValLive
                  let am' := mergeDead st.am amLive'
                  obtain ⟨nextLs, hAtAfter, hStackEmpty, ⟨nextImg⟩⟩ :=
                    CodeImage.resumeEffectLocal st.image st.emptyStack hDest hExtAm hValNew hAtSet
                  -- Trace observation agreement (covers both visible public/report and silent private!)
                  have hIsPubEq : Spec.isPublic mod srcEvent = (q.publicIO || report.isSome) := by
                    simp [Spec.isPublic, srcEvent, q, hFind, hExtern, hNotPanic, Bool.or_comm]
                  have hObsMatch : obs = if Spec.isPublic mod srcEvent then
                      some (observed mod srcEvent) else none := by
                    rw [hIsPubEq]
                    by_cases hVis : (q.publicIO || report.isSome) = true
                    · rw [ite_eq_left hVis] at hSeen ⊢
                      exact hSeen xs r hArgsObs hResObs
                    · have hHid : (q.publicIO || report.isSome) = false := by
                        cases h : (q.publicIO || report.isSome) <;> simp_all
                      rw [ite_eq_right (by rw [hHid]; exact Bool.false_ne_true)] at hSeen ⊢
                      exact hSeen
                  have hTraceNext : TraceRel Eq
                      (finalStore.host.runtime.trace.filterMap (services.observe tgt))
                      (publicObservedTrace mod nextSpecRt.trace) := by
                    change TraceRel Eq ((st.store.host.runtime.trace.push
                      (concreteReq.event st.store.host.runtime.heap st.store.host.runtime.world
                        c.toLaneValue world)).filterMap
                      (services.observe tgt)) (publicObservedTrace mod (st.rt.trace.push srcEvent))
                    exact traceRel_pushObserved st.traceRel (hObsEq.trans hObsMatch)
                  -- Dispatch `Spec.continueLet` (`st.n + 2 → st.n + 3`): either `.ok v` → `.next`,
                  -- or failed narrowing `.error .invalid` → `.sourceFaultAfter`.
                  obtain ⟨hLetNotVoid, hLetErCompat⟩ := extern_let_type_compat_of_lowered
                    st.lowered st.declCode (hBody ▸ st.bodySub) hVal hFind hExtern hLetTy hCalleeTy hAbiCallee
                  rcases checkedValue_let_eq_or_fault hPost.typed hLetNotVoid hLetErCompat with
                    hChkLet | hChkFault
                  · have hAt3 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        (Spec.start mod entry input.args input.rt) (st.n + 3) =
                        .inr ⟨.code (Spec.boundScope st.sc d.fvarId v) tail, st.sFrames, nextSpecRt⟩ := by
                      rw [Spec.atTime, hAt2]
                      simp [Spec.step, Spec.advance, Spec.continueLet, hChkLet, Spec.boundScope,
                        Bind.bind, Except.bind, pure, Except.pure]
                    have hHiddenNext : ∀ (i : Nat), i ≤ finalStore.host.runtime.trace.size →
                        (∀ j, i ≤ j → (hj : j < finalStore.host.runtime.trace.size) →
                          services.observe tgt finalStore.host.runtime.trace[j] = none) →
                        (match i with
                         | 0 => init.world
                         | k + 1 =>
                           match finalStore.host.runtime.trace[k]? with
                           | some e => e.worldAfter
                           | none => init.world) = finalStore.host.runtime.world := by
                      change ∀ i, i ≤ (st.store.host.runtime.trace.push
                        (concreteReq.event st.store.host.runtime.heap st.store.host.runtime.world
                          c.toLaneValue world)).size → _
                      by_cases hVis : Spec.isPublic mod srcEvent = true
                      · exact hiddenWorld_push_visible rfl
                          ⟨observed mod srcEvent, by rw [hObsEq, hObsMatch, ite_eq_left hVis]⟩
                      · have hPriv : q.publicIO = false := by
                          rw [hIsPubEq] at hVis
                          cases hp : q.publicIO <;> simp [hp] at hVis ⊢
                        have hWStay : world = st.store.host.runtime.world :=
                          (hPost.privateWorld (by simp [hPriv])).trans st.worldEq.symm
                        exact hiddenWorld_push_silent st.hiddenWorld rfl hWStay
                    -- InstanceImage, PersistentPreserved, WithinBudget, KindSound, Hygiene
                    have hCachesNext : InstanceImage art init am' nextSpecRt.globals finalStore :=
                      st.cachesRel.frame_external hExtAm concreteReq
                        { value := c.toLaneValue, heap := mem, world }
                    have hPersStep : PersistentPreserved st.rt.heap h :=
                      persistentPreserved_of_leafPost hOwns hPost
                    have hChargeNext : budgetGuard → WithinBudget init.state.mem input.rt →
                        WithinBudget finalStore.host.runtime.heap nextSpecRt := by
                      intro hG hW0
                      have hFrugal := ctxExt.frugalOfGuard hG
                      have hOldB := st.chargeKeep hG hW0
                      have hBound := (hFrugal q st.rt.heap st.store.host.runtime.heap amLive
                        concreteArgs.toArray st.rt.world hQWell hLiveHeap hLiveArgs).2
                        v h world report c mem world obs hSrcReply hTgtOk
                      simp only [requestBytes, hArgsObs, q] at hBound
                      change WithinBudget mem ⟨h, st.rt.globals, world, st.rt.trace.push srcEvent⟩
                      unfold WithinBudget at hOldB ⊢
                      simp only [srcEvent, traceBytes_push]
                      omega
                    have hValKy : ∀ k', findLocalKind? (st.fn.params.toList ++ st.fn.locals.toList) d.fvarId = some k' →
                        ValueMatchesKind k' v := by
                      intro k' hk'; rw [hFindY] at hk'; cases hk'
                      exact (valueMatchesKind_of_leanCompatible_iff hCompatY).mp
                        (valueMatchesKind_of_matchesType hAbiCallee hPost.typed)
                    obtain ⟨g0, hChk0⟩ := st.checkCode; rw [hBody] at hChk0
                    obtain ⟨_, g', _, _, hChkRest⟩ := check_let_tail_dc' hChk0
                    have hHyg0 := st.hygiene; rw [hBody] at hHyg0
                    simp only [ImpureHygiene.codeBinders] at hHyg0
                    obtain ⟨hFreshD, hTailHyg⟩ := binderNamesUnique_let_step hHyg0
                    have hEnvExtD : EnvExtends st.sc.env (Spec.boundScope st.sc d.fvarId v).env :=
                      EnvExtends.cons_fresh fun p hp => hFreshD p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
                    exact ⟨.next
                      { st with
                        n := st.n + 3
                        time := st.time + calleeDecl.params.size + 2
                        sc := Spec.boundScope st.sc d.fvarId v
                        body := tail
                        rt := nextSpecRt
                        am := am'
                        store := finalStore
                        ls := nextLs
                        code := restCode
                        prog := restProg
                        curFlow := flowRest
                        bodySub := .letTail (hBody ▸ st.bodySub)
                        checkCode := ⟨g', hChkRest⟩
                        compiled := hRestComp
                        emitted := hRestEmit
                        validated := hRestVal
                        image := nextImg
                        emptyStack := hStackEmpty
                        kindSound := KindSound.bind st.kindSound hValKy
                        hygiene := by simpa [Spec.boundScope] using hTailHyg
                        labelStack := (st.labelStack.weakenFlow hBrSub).extendEnv hEnvExtD
                        stackRel := st.stackRel.mono customFrameMono hExtAm
                        sourceAt := hAt3
                        traceRel := hTraceNext
                        worldEq := rfl
                        hiddenWorld := hHiddenNext
                        cachesRel := hCachesNext
                        genuineLift := fun hGen hP => st.genuineLift hGen (persistentPreserved_trans hPersStep hP)
                        amExt := st.amExt.trans hExtAm
                        heapRel := hHeapNew
                        descriptors := st.descriptors
                        ready := rfl
                        chargeKeep := hChargeNext
                        targetAt := hAtAfter }
                      (by dsimp only; omega) (by dsimp only; omega) (.inl (by dsimp only; omega))⟩
                  · have hFault3 : Spec.atTime mod (Spec.stickyRcPolicy .bits32) oracle
                        (Spec.start mod entry input.args input.rt) (st.n + 3) =
                        .inl (.goesWrong nextSpecRt.trace) := by
                      rw [Spec.atTime, hAt2]
                      simp [Spec.step, Spec.advance, Spec.continueLet, hChkFault, Bind.bind, Except.bind]
                    exact ⟨.sourceFaultAfter (st.n + 3) nextSpecRt.trace hFault3
                      (st.time + calleeDecl.params.size + 2) _ hAtAfter hTraceNext⟩
  · exact ⟨.sourceFault faultN st.rt.trace hFault rfl⟩

/-! ## General external call step -/

/-- The checker rules out reached calls to a panic reporter. All other
calls use the ordinary host service with the checked argument graph. -/
theorem externalCall_obligation {reuse : FirTalos.Concrete.Hosting}
    {mod : Spec.Module} {entry : Name} {art : HostedArtifact}
    {tables : ClosureTables} {hosts : FirTalos.Concrete.ResolvedHosts}
    {services : HostServices} {oracle : Spec.ExternalOracle .bits32} {tgt : TargetOracle}
    {caches : Array Name} {closureCands : Option (Array Spec.Decl)}
    {CustomFrame : List (Spec.Frame .bits32) → List StructuredWasmFrame → AddrMap → AbiKind → Prop}
    {budgetGuard : Prop}
    {input : SourceInput} {init : TargetInit} {am0 : AddrMap}
    {initial : StructuredWasmState Host}
    (accepted : Accepted mod entry)
    (admissible : Spec.ExternalOracle.Admissible mod oracle)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (customFrameMono :
      ∀ {sf wf a a' rk}, CustomFrame sf wf a rk → a.Extends a' → CustomFrame sf wf a' rk)
    (ctxExt : HostedExternalCallContext mod entry art tables hosts services oracle tgt
      caches closureCands CustomFrame budgetGuard input init am0 initial reuse) :
    ∀ (st : SimStateRel mod entry art tables hosts services oracle tgt caches closureCands
        CustomFrame budgetGuard input init am0 initial reuse)
      (d : LCNF.LetDecl .impure) (callee : Name) (args : Array Spec.Arg) (tail : Spec.Code)
      (calleeDecl : Spec.Decl) (attr : ExternAttrData),
      st.body = .let d tail → d.value = .fap callee args → args.isEmpty = false →
      mod.program.findDecl? callee = some calleeDecl → calleeDecl.value = .extern attr →
      Nonempty (GeneralStepOutcome st) := by
  intro st d callee args tail calleeDecl attr hBody hVal hNonempty hFind hExtern
  cases hPanic : Spec.isPanicCore callee attr with
  | true =>
      have hFalse := (checkedExternal_of_accepted accepted ctxExt.entryArgs ctxExt.initialOwned
        admissible (hBody ▸ st.sourceAt) hVal hFind hExtern).1
      rw [hPanic] at hFalse; cases hFalse
  | false =>
      exact @ordinary_externalCall_outcome reuse mod entry art tables hosts services oracle tgt
        caches closureCands CustomFrame budgetGuard input init am0 initial
        accepted admissible resolved customFrameMono ctxExt
        st d callee args tail calleeDecl attr hBody hVal hNonempty hFind hExtern hPanic

end FirTalos.HostedSteps
