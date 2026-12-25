import FirTalos.Binary.LinkedRuns
import FirTalos.HostedModel
import FirTalos.HostedRuntimeLaws
import FirTalos.HostedAllocation
import FirTalos.HostedReturn

/-!
# `Linking.Ideal` and `Ideal.Laws` for the concrete hosted machine

This file instantiates `FirTalos.Linking.Ideal` for the concrete hosted
`returnMachine` (`hostedIdeal`) and proves `Ideal.Laws` (`hostedIdeal_laws` /
`hostedArtifact_ideal_laws`) for every adapted module, every allocator mode
(`Hosting.frontier` and `Hosting.lists guard`), every resolved host environment
(`resolveHostsIn reuse source = .ok hosts`), every cache projection, and every
`SafeTrapFallback`.

Key components:
1. `hostedIdeal` agrees definitionally with `returnMachine` and `TraceRuns`
   (`hostedIdeal_step_eq`, `hostedIdeal_runs_iff`).
2. `hostedAtomic_isEmitted` and `execOne_hostedAtomic_trap_eq`: every
   `hostedAtomic` instruction is an emitted atomic instruction and leaves the
   store completely unchanged if it traps.
3. `HostTrapLaw` and `resolvedHostTrapLaw`: every host function resolved by
   `resolveHostsIn reuse source` (all runtime operations in both `.frontier` and
   `.lists guard` modes, plus all `externalFn` / `externalVoidFn` imports)
   leaves `store.host.runtime` (`heap`, `globals`, `trace`, `world`) unchanged
   when it traps, modifying only `failure?`.
4. `hostedIdeal_laws` / `hostedArtifact_ideal_laws`: full `Linking.Ideal.Laws`.
5. `classifyHeapTrap_safe_is_exhausted` and `hostedIdeal_trap_classified`:
   companion theorems showing that under an unsafe fallback (such as
   `fun _ s => .goesWrong s.host.runtime.trace`), any safe trap classification
   forces an exhaustion error (`addressSpaceExhausted` or `hostExhausted`,
   matching `Allocating.endsIsOom`) and—from any clean store `a.host.failure? = none`
   on a hosted step instruction—an actual imported call `i = .call id` with
   `mod.imports[id]? = some imp`.
-/

set_option autoImplicit false

namespace FirTalos.Linking

open Wasm Fir.Wasm Fir.Wasm.Concrete Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedTrace FirTalos.HostedSteps FirTalos.HostedRuntimeLaws

/-! ## 1. Concrete `hostedIdeal` -/

/-- The `Linking.Ideal` view of the concrete hosted `returnMachine`. -/
def hostedIdeal (cache : CacheProjection)
    (fallback : Nat → Wasm.Store Host → HostedOutcome) :
    Ideal Host ConcreteExternalEvent RawTargetResult where
  atomic := hostedAtomic
  trace s := s.host.runtime.trace
  world s := s.host.runtime.world
  terminal := readReturn cache
  classify := classifyHeapTrap (viewEvents id) fallback

theorem hostedIdeal_step_eq (cache : CacheProjection)
    (fallback : Nat → Wasm.Store Host → HostedOutcome)
    (mod : Wasm.Module) (env : Wasm.HostEnv Host) :
    (hostedIdeal cache fallback).step mod env = returnMachine cache fallback mod env :=
  rfl

theorem hostedIdeal_runs_iff (cache : CacheProjection)
    (fallback : Nat → Wasm.Store Host → HostedOutcome)
    (mod : Wasm.Module) (env : Wasm.HostEnv Host)
    (start : StructuredWasmState Host) (behavior : HostedOutcome) :
    (hostedIdeal cache fallback).Runs mod env start behavior ↔
      TraceRuns (returnMachine cache fallback mod env) hostedTrace hostedWorld start behavior :=
  Iff.rfl

/-! ## 2. `hostedAtomic` emission and trap store preservation -/

theorem hostedAtomic_isEmitted {i : Wasm.Instruction} (h : hostedAtomic i = true) :
    IsEmittedAtomicInstruction i := by
  cases i <;> simp [hostedAtomic] at h <;> trivial

/-- Among the 11 `hostedAtomic` instructions, only `.unreachable` can trap, and
it leaves the store unchanged. -/
theorem execOne_hostedAtomic_trap_eq {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {a a' : Wasm.Store Host} {l : Wasm.Locals} {i : Wasm.Instruction} {msg : String}
    (hAtomic : hostedAtomic i = true)
    (hTrap : Wasm.execOne 1 mod a l i env = .Trap a' msg) :
    a' = a := by
  cases i with
  | localGet idx =>
      unfold Wasm.execOne at hTrap
      cases h : l.get idx <;> rw [h] at hTrap <;> cases hTrap
  | localSet idx =>
      unfold Wasm.execOne at hTrap
      cases hv : l.values with
      | nil => rw [hv] at hTrap; cases hTrap
      | cons v vs =>
          rw [hv] at hTrap; dsimp only at hTrap
          cases hs : l.set? idx v <;> rw [hs] at hTrap <;> cases hTrap
  | globalGet idx =>
      unfold Wasm.execOne at hTrap
      cases hg : a.globals.globals[idx]? <;> rw [hg] at hTrap <;> cases hTrap
  | globalSet idx =>
      unfold Wasm.execOne at hTrap
      cases hv : l.values with
      | nil => rw [hv] at hTrap; cases hTrap
      | cons v vs =>
          rw [hv] at hTrap; dsimp only at hTrap
          cases hg : a.globals.globals[idx]? <;> rw [hg] at hTrap <;> cases hTrap
  | const _ => unfold Wasm.execOne at hTrap; cases hTrap
  | constI64 _ => unfold Wasm.execOne at hTrap; cases hTrap
  | f64Const _ => unfold Wasm.execOne at hTrap; cases hTrap
  | f32ReinterpretI32 =>
      unfold Wasm.execOne at hTrap
      cases hv : l.values with
      | nil => rw [hv] at hTrap; cases hTrap
      | cons v vs => rw [hv] at hTrap; cases v <;> cases hTrap
  | eq =>
      unfold Wasm.execOne at hTrap
      cases hv : l.values with
      | nil => rw [hv] at hTrap; cases hTrap
      | cons v1 rest =>
          rw [hv] at hTrap
          cases v1 <;> try cases hTrap
          cases rest with
          | nil => cases hTrap
          | cons v2 vs => cases v2 <;> cases hTrap
  | eqI64 =>
      unfold Wasm.execOne at hTrap
      cases hv : l.values with
      | nil => rw [hv] at hTrap; cases hTrap
      | cons v1 rest =>
          rw [hv] at hTrap
          cases v1 <;> try cases hTrap
          cases rest with
          | nil => cases hTrap
          | cons v2 vs => cases v2 <;> cases hTrap
  | unreachable =>
      unfold Wasm.execOne at hTrap
      cases hTrap
      rfl
  | _ => simp [hostedAtomic] at hAtomic

/-! ## 3. Unconditional `HostTrapLaw` for all concrete resolved hosts -/

/-- A host function whose traps leave the concrete runtime state (`heap`,
`globals`, `trace`, `world`) unchanged, updating at most `failure?`. -/
def HostTrapLaw (fn : Wasm.HostFn Host) : Prop :=
  ∀ {before args after msg},
    fn.invoke before args = .Trap after msg →
      after.host.runtime = before.host.runtime

/-- Per-slot trap-preservation law for a resolved host table. -/
def ResolvedHostTrapLaw (hosts : FirTalos.Concrete.ResolvedHosts) : Prop :=
  ∀ {index : Nat} {fn : Wasm.HostFn Host},
    hosts.env.funcs[index]? = some fn → HostTrapLaw fn

private theorem trap_runtime_eq {before after : Wasm.Store Host}
    {failure : HostFailure} {msg : String}
    (h : trap before failure = .Trap after msg) :
    after.host.runtime = before.host.runtime := by
  unfold trap at h
  cases h
  rfl

theorem externalFn_trap_law (operation : ExternalOperation) (resultKind : AbiKind) :
    HostTrapLaw (externalFn operation resultKind) := by
  intro before args after msg hTrap
  unfold externalFn externalStep at hTrap
  dsimp only at hTrap
  repeat' split at hTrap
  all_goals cases hTrap
  all_goals rfl

theorem externalVoidFn_trap_law (operation : ExternalOperation) :
    HostTrapLaw (externalVoidFn operation) := by
  intro before args after msg hTrap
  unfold externalVoidFn externalVoidStep at hTrap
  dsimp only at hTrap
  repeat' split at hTrap
  all_goals cases hTrap
  all_goals rfl

private theorem reuseStep_trap_law
    {operation : RuntimeOp}
    {invoke : Wasm.Store Host → List Wasm.Value → Wasm.HostResult Host}
    (selected : reuseStep? operation = some invoke)
    {before after : Wasm.Store Host} {args : List Wasm.Value} {msg : String}
    (hTrap : invoke before args = .Trap after msg) :
    after.host.runtime = before.host.runtime := by
  unfold reuseStep? at selected
  split at selected
  case h_5 =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp selected
    simp only [boxReuse, allocStep] at hTrap
    repeat' split at hTrap
    all_goals cases hTrap
    all_goals rfl
  all_goals cases selected
  all_goals simp only [naturalLiteralReuse, stringLiteralReuse, allocCtorReuse, partialApplyReuse,
    decrementReuse, deleteReuse, allocStep, releaseStep] at hTrap
  all_goals repeat' split at hTrap
  all_goals cases hTrap
  all_goals rfl

private theorem runtimeHostTrapLaws :
    ∀ {op : RuntimeOp} {fn : Wasm.HostFn Host},
      FirTalos.Concrete.hostFn? op = some fn → HostTrapLaw fn := by
  intro op fn selected before args after msg hTrap
  cases op with
  | literal value result =>
      cases value with
      | nat value =>
          have hEq : fn = naturalLiteralFn value :=
            (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
          subst hEq
          unfold naturalLiteralFn naturalLiteralStep at hTrap
          dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | str value =>
          have hEq : fn = stringLiteralFn value :=
            (Option.some.inj (by simpa [FirTalos.Concrete.hostFn?] using selected)).symm
          subst hEq
          unfold stringLiteralFn stringLiteralStep at hTrap
          dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | uint8 _ | uint16 _ | uint32 _ | uint64 _ | usize _ =>
          simp [FirTalos.Concrete.hostFn?] at selected
  | allocCtor info fields result =>
      have hEq : fn = allocCtorFn info fields result :=
        (Option.some.inj selected).symm
      subst hEq
      unfold allocCtorFn allocCtorStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | objectProj index result =>
      have hEq : fn = objectProjFn index := (Option.some.inj selected).symm
      subst hEq
      unfold objectProjFn objectProjStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | usizeProj index =>
      have hEq : fn = usizeProjFn index := (Option.some.inj selected).symm
      subst hEq
      unfold usizeProjFn usizeProjStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | scalarProj width offset kind =>
      cases kind with
      | uint8 | uint16 | uint32 | uint64 | float32 | float =>
          have hEq := selectedScalarProjFunction (by simp) selected
          subst hEq
          unfold scalarProjFn scalarProjStep at hTrap
          dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | object | tagged | tobject | erased | reuseToken | usize =>
          cases (show (none : Option _) = some fn from selected)
  | cacheSet declaration kind =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have hEq : fn = cacheSetFn declaration kind := selected'.2.symm
      subst hEq
      unfold cacheSetFn cacheSetStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | partialApply target arity fixed fields result =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have hEq : fn = partialApplyFn target arity fixed fields result := selected'.2.symm
      subst hEq
      unfold partialApplyFn partialApplyStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | closureApply _ _ =>
      simp [FirTalos.Concrete.hostFn?] at selected
  | closureMatches target arity fixed =>
      have hEq : fn = closureMatchesFn target arity fixed := (Option.some.inj selected).symm
      subst hEq
      unfold closureMatchesFn closureMatchesStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | closureProj target arity fixed index result =>
      have selected' := by simpa [FirTalos.Concrete.hostFn?] using selected
      have hEq : fn = closureProjFn target arity fixed index result := selected'.2.symm
      subst hEq
      unfold closureProjFn closureProjStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | reset count =>
      have hEq : fn = resetFn count := (Option.some.inj selected).symm
      subst hEq
      unfold resetFn resetStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | reuse info updateHeader fields result =>
      have hEq : fn = reuseFn info updateHeader fields result := (Option.some.inj selected).symm
      subst hEq
      unfold reuseFn reuseStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | box scalar result =>
      cases scalar with
      | uint8 =>
          have hEq := selectedBoxFunction (kind := .uint8) selected; subst hEq
          unfold boxFn boxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | uint16 =>
          have hEq := selectedBoxFunction (kind := .uint16) selected; subst hEq
          unfold boxFn boxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | uint32 =>
          have hEq := selectedBoxFunction (kind := .uint32) selected; subst hEq
          unfold boxFn boxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | uint64 =>
          have hEq := selectedBoxFunction (kind := .uint64) selected; subst hEq
          unfold boxFn boxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | usize =>
          have hEq := selectedBoxFunction (kind := .usize) selected; subst hEq
          unfold boxFn boxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | float32 =>
          have hEq := selectedBoxFunction (kind := .float32) selected; subst hEq
          unfold boxFn boxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | float =>
          have hEq := selectedBoxFunction (kind := .float) selected; subst hEq
          unfold boxFn boxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | object | tagged | tobject | erased | reuseToken =>
          cases (show (none : Option _) = some fn from selected)
  | unbox scalar =>
      cases scalar with
      | uint8 =>
          have hEq := selectedUnboxFunction (kind := .uint8) selected; subst hEq
          unfold unboxFn unboxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | uint16 =>
          have hEq := selectedUnboxFunction (kind := .uint16) selected; subst hEq
          unfold unboxFn unboxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | uint32 =>
          have hEq := selectedUnboxFunction (kind := .uint32) selected; subst hEq
          unfold unboxFn unboxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | uint64 =>
          have hEq := selectedUnboxFunction (kind := .uint64) selected; subst hEq
          unfold unboxFn unboxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | usize =>
          have hEq := selectedUnboxFunction (kind := .usize) selected; subst hEq
          unfold unboxFn unboxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | float32 =>
          have hEq := selectedUnboxFunction (kind := .float32) selected; subst hEq
          unfold unboxFn unboxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | float =>
          have hEq := selectedUnboxFunction (kind := .float) selected; subst hEq
          unfold unboxFn unboxStep at hTrap; dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | object | tagged | tobject | erased | reuseToken =>
          cases (show (none : Option _) = some fn from selected)
  | isShared =>
      have hEq : fn = isSharedFn := (Option.some.inj selected).symm
      subst hEq
      unfold isSharedFn isSharedStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | objectSet index fieldKind =>
      have hEq : fn = objectSetFn index fieldKind := (Option.some.inj selected).symm
      subst hEq
      unfold objectSetFn objectSetStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | usizeSet index =>
      have hEq : fn = usizeSetFn index := (Option.some.inj selected).symm
      subst hEq
      unfold usizeSetFn usizeSetStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | scalarSet width offset kind =>
      cases kind with
      | uint8 | uint16 | uint32 | uint64 | float32 | float =>
          have hEq := selectedScalarSetFunction (by simp) selected
          subst hEq
          unfold scalarSetFn scalarSetStep at hTrap
          dsimp only at hTrap
          repeat' split at hTrap
          all_goals cases hTrap
          all_goals rfl
      | object | tagged | tobject | erased | reuseToken | usize =>
          cases (show (none : Option _) = some fn from selected)
  | setTag tag =>
      have hEq : fn = setTagFn tag := (Option.some.inj selected).symm
      subst hEq
      unfold setTagFn setTagStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | inc amount check =>
      have hEq : fn = incrementFn amount check := (Option.some.inj selected).symm
      subst hEq
      unfold incrementFn incrementStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | dec amount check objectFields? =>
      have hEq : fn = decrementFn amount check objectFields? := (Option.some.inj selected).symm
      subst hEq
      unfold decrementFn decrementStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | delete =>
      have hEq : fn = deleteFn := (Option.some.inj selected).symm
      subst hEq
      unfold deleteFn deleteStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl
  | getTag =>
      have hEq : fn = getTagFn := (Option.some.inj selected).symm
      subst hEq
      unfold getTagFn getTagStep at hTrap
      dsimp only at hTrap
      repeat' split at hTrap
      all_goals cases hTrap
      all_goals rfl

theorem runtimeHostTrapLawsIn (reuse : FirTalos.Concrete.Hosting) :
    ∀ {op : RuntimeOp} {fn : Wasm.HostFn Host},
      FirTalos.Concrete.hostFnIn? reuse op = some fn → HostTrapLaw fn := by
  cases reuse with
  | frontier => exact runtimeHostTrapLaws
  | lists guard =>
      intro op fn selected before args after msg hTrap
      obtain ⟨f, picked, rfl⟩ := Option.map_eq_some_iff.mp selected
      unfold CallGuard.wrap at hTrap
      dsimp only at hTrap
      split at hTrap
      · simp only [FirTalos.Concrete.reusingFn?, Option.map_eq_some_iff] at picked
        obtain ⟨baseFn, baseSelected, rfl⟩ := picked
        cases hReuse : reuseStep? op with
        | none =>
            simp only [hReuse] at hTrap
            exact runtimeHostTrapLaws baseSelected hTrap
        | some invoke =>
            simp only [hReuse] at hTrap
            exact reuseStep_trap_law hReuse hTrap
      · exact trap_runtime_eq hTrap

/-- Every host function in a resolved host table preserves `store.host.runtime`
(hence `trace`, `world`, `heap`, and `globals`) whenever it traps, across both
`.frontier` and `.lists guard` hosting modes and all external imports. -/
theorem resolvedHostTrapLaw
    {reuse : FirTalos.Concrete.Hosting} {source : Fir.Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts) :
    ResolvedHostTrapLaw hosts := by
  intro index fn selected
  have count := FirTalos.Concrete.resolveHosts_preserves_import_count resolved
  have inSource : index < source.imports.size := by
    have inHosts : index < hosts.env.funcs.length :=
      (List.getElem?_eq_some_iff.mp selected).1
    simpa [FirTalos.Concrete.ResolvedHosts.env, count] using inHosts
  let sourceImport := source.imports[index]'inSource
  have sourceAt : source.imports[index]? = some sourceImport :=
    Array.getElem?_eq_getElem inSource
  obtain ⟨host, hostAt, _⟩ :=
    FirTalos.Concrete.resolveHosts_import_key_at resolved sourceAt
  have functionEq : fn = host.function := by
    have selected' : some host.function = some fn := by
      simpa [FirTalos.Concrete.ResolvedHosts.env, List.getElem?_map, hostAt] using selected
    exact (Option.some.inj selected').symm
  cases sourceKey : sourceImport.key with
  | runtime operation =>
      obtain ⟨selectedHost, selectedAt, hostFnSelected, _⟩ :=
        FirTalos.Concrete.resolveHostsIn_runtime_at resolved sourceAt sourceKey
      have sameHost : selectedHost = host :=
        (Option.some.inj (hostAt.symm.trans selectedAt)).symm
      have hostFnAt : FirTalos.Concrete.hostFnIn? reuse operation = some host.function := by
        simpa [sameHost] using hostFnSelected
      rw [functionEq]
      intro before args after msg hTrap
      exact runtimeHostTrapLawsIn reuse hostFnAt hTrap
  | external name =>
      obtain ⟨types, resultKind?, selectedHost, _, _, _, selectedAt, functionSelected⟩ :=
        FirTalos.Concrete.resolveHostsIn_external_at resolved sourceAt sourceKey
      have sameHost : selectedHost = host :=
        (Option.some.inj (hostAt.symm.trans selectedAt)).symm
      rw [sameHost] at functionSelected
      cases resultKind? with
      | none =>
          rw [functionEq, functionSelected]
          intro before args after msg hTrap
          exact externalVoidFn_trap_law {
            name
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature
            isPanicCore := types.isPanicCore } hTrap
      | some resultKind =>
          rw [functionEq, functionSelected]
          intro before args after msg hTrap
          exact externalFn_trap_law {
            name
            paramTypes := types.params
            resultType := types.result
            signature := sourceImport.signature
            isPanicCore := types.isPanicCore } resultKind hTrap

/-- Any trapping imported call in a resolved host environment preserves
`store.host.runtime` (and therefore `trace` and `world`). -/
theorem execOne_importedCall_trap_preserves_runtime
    {reuse : FirTalos.Concrete.Hosting} {source : Fir.Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {mod : Wasm.Module}
    {a a' : Wasm.Store Host} {l : Wasm.Locals} {id : Nat} {imp : Wasm.ImportDecl}
    {msg : String}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (imported : mod.imports[id]? = some imp)
    (hTrap : Wasm.execOne 1 mod a l (.call id) hosts.env = .Trap a' msg) :
    a'.host.runtime = a.host.runtime := by
  rw [Wasm.execOne.eq_def] at hTrap
  dsimp only at hTrap
  unfold Wasm.run at hTrap
  simp only [imported] at hTrap
  cases hFn : hosts.env.funcs[id]? with
  | none => rw [hFn] at hTrap; cases hTrap
  | some fn =>
      rw [hFn] at hTrap
      dsimp only at hTrap
      cases hInv : fn.invoke a (l.values.take imp.params.length).reverse with
      | Return vs st' => rw [hInv] at hTrap; cases hTrap
      | Throw st' tag args => rw [hInv] at hTrap; cases hTrap
      | Trap st' m =>
          rw [hInv] at hTrap
          cases hTrap
          exact resolvedHostTrapLaw resolved hFn hInv

/-- Any trapping `execOne 1` step reachable from `targetStepWithTerminal hostedAtomic`
preserves `store.host.runtime` (hence `trace` and `world`). -/
theorem execOne_hosted_trap_preserves_runtime
    {reuse : FirTalos.Concrete.Hosting} {source : Fir.Wasm.Module}
    {hosts : FirTalos.Concrete.ResolvedHosts} {mod : Wasm.Module}
    {a a' : Wasm.Store Host} {l : Wasm.Locals} {i : Wasm.Instruction} {msg : String}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (hAllowed : hostedAtomic i = true ∨ ∃ id imp, i = .call id ∧ mod.imports[id]? = some imp)
    (hTrap : Wasm.execOne 1 mod a l i hosts.env = .Trap a' msg) :
    a'.host.runtime = a.host.runtime := by
  rcases hAllowed with hAtomic | ⟨id, imp, rfl, imported⟩
  · rw [execOne_hostedAtomic_trap_eq hAtomic hTrap]
  · exact execOne_importedCall_trap_preserves_runtime resolved imported hTrap

/-! ## 4. Trap fallback predicates, `readReturn` safety, and `Ideal.Laws` -/

/-- A fallback trap classifier whose safe outcomes are always exhaustion at the
trapped store's own trace and world. Satisfied trivially by `.goesWrong`
fallbacks (e.g. `fun _ s => .goesWrong s.host.runtime.trace`) as well as any
exhaustion-only fallback. -/
def SafeTrapFallback (fallback : Nat → Wasm.Store Host → HostedOutcome) : Prop :=
  ∀ n s c, fallback n s = c → c.isSafe →
    ∃ e, c = .exhausted s.host.runtime.trace s.host.runtime.world e

/-- A fallback trap classifier that never produces a safe outcome (such as
`fun _ s => .goesWrong s.host.runtime.trace`). Every `UnsafeTrapFallback` is
also a `SafeTrapFallback`. -/
def UnsafeTrapFallback (fallback : Nat → Wasm.Store Host → HostedOutcome) : Prop :=
  ∀ n s, ¬ (fallback n s).isSafe

theorem unsafeTrapFallback_goesWrong :
    UnsafeTrapFallback (fun _ s => .goesWrong s.host.runtime.trace) := by
  intro _ _ h
  exact h

theorem UnsafeTrapFallback.safe {fallback : Nat → Wasm.Store Host → HostedOutcome}
    (h : UnsafeTrapFallback fallback) : SafeTrapFallback fallback :=
  fun n s _ hEq hSafe => False.elim (h n s (hEq ▸ hSafe))

theorem safeTrapFallback_goesWrong :
    SafeTrapFallback (fun _ s => .goesWrong s.host.runtime.trace) :=
  unsafeTrapFallback_goesWrong.safe

theorem readReturn_safe_terminates (cache : CacheProjection)
    {store : Wasm.Store Host} {vs : List Wasm.Value}
    (safe : (readReturn cache store vs).isSafe) :
    ∃ r, readReturn cache store vs =
      .terminates store.host.runtime.trace store.host.runtime.world r := by
  unfold readReturn at safe ⊢
  cases vs with
  | nil => exact safe.elim
  | cons w rest =>
      cases rest with
      | cons _ _ => exact safe.elim
      | nil =>
          cases hLane : returnedLane w with
          | none => simp [hLane, Behavior.isSafe] at safe
          | some v =>
              simp only [hLane]
              exact ⟨⟨⟨store.host.runtime.heap, cache store⟩, v⟩, rfl⟩

theorem classifyHeapTrap_safe_exhausted
    {fallback : Nat → Wasm.Store Host → HostedOutcome}
    (hFall : SafeTrapFallback fallback) {k : Nat} {store : Wasm.Store Host}
    (safe : (classifyHeapTrap (viewEvents id) fallback k store).isSafe) :
    ∃ e, classifyHeapTrap (viewEvents id) fallback k store =
      .exhausted store.host.runtime.trace store.host.runtime.world e := by
  rcases classifyHeapTrap_cases (viewEvents id) fallback store with hEq | ⟨w, hw⟩
  · rw [hEq k] at safe ⊢
    exact hFall k store _ rfl safe
  · exact ⟨{ w with stepIndex := k }, by simpa [viewEvents] using hw k⟩

private theorem hostedIdeal_step_end_cases
    {cache : CacheProjection} {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {mod : Wasm.Module} {env : Wasm.HostEnv Host} {k : Nat}
    {s : StructuredWasmState Host} {c : HostedOutcome}
    (hStep : (hostedIdeal cache fallback).step mod env k s = .inl c)
    (safe : c.isSafe) :
    (∃ vs, s.control = .halted vs ∧ c = readReturn cache s.store vs) ∨
    ∃ l i rest st msg,
      s.control = .running l (i :: rest) ∧
      (hostedAtomic i = true ∨ ∃ id imp, i = .call id ∧ mod.imports[id]? = some imp) ∧
      Wasm.execOne 1 mod s.store l i env = .Trap st msg ∧
      c = classifyHeapTrap (viewEvents id) fallback k st := by
  obtain ⟨store, control, frames⟩ := s
  change targetStepWithTerminal hostedAtomic (fun st => st.host.runtime.trace)
    (readReturn cache) (classifyHeapTrap (viewEvents id) fallback)
    mod env k ⟨store, control, frames⟩ = .inl c at hStep
  cases control with
  | halted vs =>
      cases frames with
      | nil =>
          simp only [targetStepWithTerminal, Sum.inl.injEq] at hStep
          exact .inl ⟨vs, rfl, hStep.symm⟩
      | cons _ _ =>
          simp only [targetStepWithTerminal, Sum.inl.injEq] at hStep
          rw [← hStep] at safe; exact safe.elim
  | breaking level locals =>
      cases frames with
      | nil =>
          cases level <;> (simp only [targetStepWithTerminal, Sum.inl.injEq] at hStep; rw [← hStep] at safe; exact safe.elim)
      | cons frame rest =>
          cases frame with
          | label _ _ _ => cases level <;> simp [targetStepWithTerminal] at hStep
          | loop _ _ _ _ _ => cases level <;> simp [targetStepWithTerminal] at hStep
          | call _ _ _ _ =>
              cases level <;> (simp only [targetStepWithTerminal, Sum.inl.injEq] at hStep; rw [← hStep] at safe; exact safe.elim)
  | returning vs =>
      cases frames with
      | nil => simp [targetStepWithTerminal] at hStep
      | cons frame rest => cases frame <;> simp [targetStepWithTerminal] at hStep
  | running locals program =>
      cases program with
      | nil =>
          cases frames with
          | nil => simp [targetStepWithTerminal] at hStep
          | cons frame rest => cases frame <;> simp [targetStepWithTerminal] at hStep
      | cons inst rest =>
          cases inst with
          | block p r body pt rt =>
              cases pt <;> cases rt <;> simp only [targetStepWithTerminal] at hStep
              · cases hStep
              · cases hStep; exact safe.elim
              · cases hStep; exact safe.elim
              · cases hStep; exact safe.elim
          | loop p r body pt rt =>
              cases pt <;> cases rt <;> simp only [targetStepWithTerminal] at hStep
              · cases hStep
              · cases hStep; exact safe.elim
              · cases hStep; exact safe.elim
              · cases hStep; exact safe.elim
          | iff p r thenBody elseBody pt rt =>
              cases pt with
              | cons _ _ =>
                  simp only [targetStepWithTerminal, Sum.inl.injEq] at hStep
                  rw [← hStep] at safe; exact safe.elim
              | nil =>
                  cases rt with
                  | cons _ _ =>
                      simp only [targetStepWithTerminal, Sum.inl.injEq] at hStep
                      rw [← hStep] at safe; exact safe.elim
                  | nil =>
                      rcases locals with ⟨ps, ls, values⟩
                      cases values with
                      | nil =>
                          simp only [targetStepWithTerminal, Sum.inl.injEq] at hStep
                          rw [← hStep] at safe; exact safe.elim
                      | cons v vs =>
                          cases v with
                          | i32 cond =>
                              by_cases hc : cond = 0 <;> simp [targetStepWithTerminal, hc] at hStep
                          | _ =>
                              simp only [targetStepWithTerminal, Sum.inl.injEq] at hStep
                              rw [← hStep] at safe; exact safe.elim
          | br level => simp [targetStepWithTerminal] at hStep
          | ret => simp [targetStepWithTerminal] at hStep
          | call id =>
              simp only [targetStepWithTerminal] at hStep
              cases hImp : mod.imports[id]? with
              | none =>
                  rw [hImp] at hStep
                  cases hFn : mod.funcs[id - mod.imports.length]? with
                  | some _ => rw [hFn] at hStep; cases hStep
                  | none =>
                      rw [hFn] at hStep
                      simp only [Sum.inl.injEq] at hStep
                      rw [← hStep] at safe; exact safe.elim
              | some imp =>
                  rw [hImp] at hStep
                  cases hExec : Wasm.execOne 1 mod store locals (.call id) env with
                  | Fallthrough _ _ => rw [hExec] at hStep; cases hStep
                  | Trap st msg =>
                      rw [hExec] at hStep
                      simp only [Sum.inl.injEq] at hStep
                      exact .inr ⟨locals, .call id, rest, st, msg, rfl,
                        .inr ⟨id, imp, rfl, hImp⟩, hExec, hStep.symm⟩
                  | _ =>
                      rw [hExec] at hStep
                      simp only [Sum.inl.injEq] at hStep
                      rw [← hStep] at safe; exact safe.elim
          | _ =>
              simp only [targetStepWithTerminal] at hStep
              split at hStep
              · rename_i hAtomic
                cases hExec : Wasm.execOne 1 mod store locals _ env with
                | Fallthrough _ _ => rw [hExec] at hStep; cases hStep
                | Trap st msg =>
                    rw [hExec] at hStep
                    simp only [Sum.inl.injEq] at hStep
                    exact .inr ⟨locals, _, rest, st, msg, rfl, .inl hAtomic, hExec, hStep.symm⟩
                | _ =>
                    rw [hExec] at hStep
                    simp only [Sum.inl.injEq] at hStep
                    rw [← hStep] at safe; exact safe.elim
              · simp only [Sum.inl.injEq] at hStep
                rw [← hStep] at safe; exact safe.elim

/-- Count 3b (`Ideal.Laws`): the concrete hosted machine satisfies
`Linking.Ideal.Laws` for every adapted module, every hosting mode
(`Hosting.frontier` or `Hosting.lists guard`), every resolved host table,
every cache projection, and every `SafeTrapFallback`. -/
theorem hostedIdeal_laws
    {reuse : FirTalos.Concrete.Hosting} {source : Fir.Wasm.Module}
    {spell : Lean.Name → String} {target : AdaptedModule}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (cache : CacheProjection)
    {fallback : Nat → Wasm.Store Host → HostedOutcome}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHostsIn reuse source = .ok hosts)
    (hFall : SafeTrapFallback fallback) :
    (hostedIdeal cache fallback).Laws target.wasmModule hosts.env where
  emitted h := hostedAtomic_isEmitted h
  grows := HostedRuntimeLaws.resolvedTargetTraceStepLaw adapted resolved
  ends {k s c} hStep safe := by
    rcases hostedIdeal_step_end_cases hStep safe with
      ⟨vs, _, rfl⟩ | ⟨l, i, rest, st, msg, _, hAllowed, hTrap, rfl⟩
    · exact .inl (readReturn_safe_terminates cache safe)
    · have hRt := execOne_hosted_trap_preserves_runtime resolved hAllowed hTrap
      obtain ⟨e, hEx⟩ := classifyHeapTrap_safe_exhausted hFall safe
      refine .inr ⟨e, ?_⟩
      simpa [hostedIdeal, hRt] using hEx

/-- Corollary of `hostedIdeal_laws` specialized to a `HostedArtifact`. -/
theorem hostedArtifact_ideal_laws
    {reuse : FirTalos.Concrete.Hosting}
    {hosts : FirTalos.Concrete.ResolvedHosts}
    (art : HostedArtifact) (cache : CacheProjection)
    {fallback : Nat → Wasm.Store Host → HostedOutcome}
    (resolved : FirTalos.Concrete.resolveHostsIn reuse art.symbolic = .ok hosts)
    (hFall : SafeTrapFallback fallback) :
    (hostedIdeal cache fallback).Laws art.adapted.wasmModule hosts.env :=
  hostedIdeal_laws cache art.adaptedFromSource resolved hFall

/-! ## 5. Companion trap classification lemmas (for `Agrees.classified` / `Allocating.endsIsOom`) -/

/-- Under an unsafe fallback (such as `fun _ s => .goesWrong s.host.runtime.trace`),
a safe `classifyHeapTrap` outcome forces `store.host.failure?` to be an explicit
exhaustion fault (`addressSpaceExhausted` or `hostExhausted`), matching
`Allocating.endsIsOom`. -/
theorem classifyHeapTrap_safe_is_exhausted
    {fallback : Nat → Wasm.Store Host → HostedOutcome}
    (hUnsafe : UnsafeTrapFallback fallback) {k : Nat} {store : Wasm.Store Host}
    (safe : (classifyHeapTrap (viewEvents id) fallback k store).isSafe) :
    (∃ requestedEnd, store.host.failure? =
      some (.runtime (.target (.memory (.addressSpaceExhausted requestedEnd))))) ∨
    (∃ witness, store.host.failure? =
      some (.runtime (.target (.hostExhausted witness)))) := by
  unfold classifyHeapTrap at safe
  split at safe
  · rename_i reqEnd hFail
    exact .inl ⟨reqEnd, hFail⟩
  · rename_i witness hFail
    exact .inr ⟨witness, hFail⟩
  · exact False.elim (hUnsafe k store safe)

private theorem execOne_call_trap_imported
    {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {a a' : Wasm.Store Host} {l : Wasm.Locals} {id : Nat} {msg : String}
    (hTrap : Wasm.execOne 1 mod a l (.call id) env = .Trap a' msg) :
    ∃ imp, mod.imports[id]? = some imp := by
  rw [Wasm.execOne.eq_def] at hTrap
  dsimp only at hTrap
  unfold Wasm.run at hTrap
  cases hImp : mod.imports[id]? with
  | some imp => exact ⟨imp, rfl⟩
  | none =>
      rw [hImp] at hTrap
      cases hFn : mod.funcs[id - mod.imports.length]? with
      | none => rw [hFn] at hTrap; cases hTrap
      | some f =>
          rw [hFn] at hTrap
          dsimp only at hTrap
          cases hBody : f.body with
          | nil =>
              rw [hBody] at hTrap
              simp [Wasm.exec] at hTrap
          | cons inst rest =>
              rw [hBody] at hTrap
              simp [Wasm.exec, Wasm.execOne.eq_def] at hTrap

/-- From a clean store (`a.host.failure? = none`), any trapping hosted step
instruction (`hostedAtomic i = true ∨ ∃ id, i = .call id`) whose trap classifies
safely under an unsafe fallback (such as `.goesWrong`) must be an actual imported
call (`i = .call id`, `mod.imports[id]? = some imp`) and must record an explicit
exhaustion failure (`addressSpaceExhausted` or `hostExhausted`). -/
theorem hostedIdeal_trap_classified
    {mod : Wasm.Module} {env : Wasm.HostEnv Host}
    {fallback : Nat → Wasm.Store Host → HostedOutcome}
    {a a' : Wasm.Store Host} {l : Wasm.Locals} {i : Wasm.Instruction}
    {msg : String} {k : Nat}
    (hUnsafe : UnsafeTrapFallback fallback)
    (hClean : a.host.failure? = none)
    (hHosted : hostedAtomic i = true ∨ ∃ id, i = .call id)
    (hTrap : Wasm.execOne 1 mod a l i env = .Trap a' msg)
    (safe : (classifyHeapTrap (viewEvents id) fallback k a').isSafe) :
    ((∃ requestedEnd, a'.host.failure? =
        some (.runtime (.target (.memory (.addressSpaceExhausted requestedEnd))))) ∨
      (∃ witness, a'.host.failure? =
        some (.runtime (.target (.hostExhausted witness))))) ∧
    ∃ id imp, i = .call id ∧ mod.imports[id]? = some imp := by
  have hEx := classifyHeapTrap_safe_is_exhausted hUnsafe safe
  refine ⟨hEx, ?_⟩
  rcases hHosted with hAtomic | ⟨id, rfl⟩
  · have hEq := execOne_hostedAtomic_trap_eq hAtomic hTrap
    rw [hEq, hClean] at hEx
    rcases hEx with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · obtain ⟨imp, hImp⟩ := execOne_call_trap_imported hTrap
    exact ⟨id, imp, rfl, hImp⟩

end FirTalos.Linking
