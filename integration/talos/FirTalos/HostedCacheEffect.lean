module

public import FirTalos.HostedCacheStep
import all FirTalos.HostedCacheStep

/-!
# Effectful generated cache misses

The cache evaluator may change the entire concrete store before returning.
The cache host and the paired Wasm global writes then continue from that
post-evaluation store, retaining its heap, trace, world, and unrelated state.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.Compiler
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine

variable {E R : Type}

open private cache_atTime_step cache_atomic_get cache_atomic_set cache_atomic_const_one
  cacheSetStep_preserves_globals from FirTalos.HostedCacheStep

/-- A cold guard reads the clear flag and enters the evaluator with the miss
label pushed. This prefix depends only on the flag in the entry store. -/
theorem cacheMiss_enterEvaluator
    {isAtomic : Wasm.Instruction → Bool}
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (atomicGet : ∀ i, isAtomic (.globalGet i) = true)
    {slot : Nat} {store : Wasm.Store Host} {locals : Wasm.Locals}
    {rest evalRest : Wasm.Program} {frames : List StructuredWasmFrame}
    {time : Nat} {start : StructuredWasmState Host}
    {evaluatorId cacheSetId : Nat}
    (flag : store.globals.globals[2 * slot]? = some (.i32 0))
    (reached : atTime
      (cacheMachine isAtomic trace terminal classify module env) start time =
      .inr ⟨store, .running locals
        (.globalGet (2 * slot) ::
          .iff 0 0 []
            [.call evaluatorId, .call cacheSetId, .globalSet (2 * slot + 1),
              .const 1, .globalSet (2 * slot)] ::
          .globalGet (2 * slot + 1) :: rest), frames⟩)
    (tail : evalRest =
      [.call cacheSetId, .globalSet (2 * slot + 1), .const 1,
        .globalSet (2 * slot)]) :
    atTime
      (cacheMachine isAtomic trace terminal classify module env) start (time + 2) =
      .inr ⟨store, .running locals (.call evaluatorId :: evalRest),
        .label 0 locals.values (.globalGet (2 * slot + 1) :: rest) :: frames⟩ := by
  subst evalRest
  let step := cacheMachine isAtomic trace terminal classify module env
  let valueIndex := 2 * slot + 1
  let flagIndex := 2 * slot
  let missBody : Wasm.Program :=
    [.call evaluatorId, .call cacheSetId, .globalSet valueIndex, .const 1,
      .globalSet flagIndex]
  let afterFlag : StructuredWasmState Host :=
    ⟨store, .running {locals with values := .i32 0 :: locals.values}
      (.iff 0 0 [] missBody :: .globalGet valueIndex :: rest), frames⟩
  let afterIf : StructuredWasmState Host :=
    ⟨store, .running locals missBody,
      .label 0 locals.values (.globalGet valueIndex :: rest) :: frames⟩
  have flagStep : step time
      ⟨store, .running locals
        (.globalGet flagIndex :: .iff 0 0 [] missBody :: .globalGet valueIndex :: rest), frames⟩ =
      .inr afterFlag := by
    simpa [step, afterFlag, cacheMachine, flagIndex, valueIndex, missBody] using
      (cache_atomic_get (isAtomic := isAtomic) trace terminal classify module env
        (atomicGet flagIndex) flag)
  have afterFlagAt : atTime step start (time + 1) = .inr afterFlag := by
    simpa [step, flagIndex, valueIndex, missBody] using cache_atTime_step reached flagStep
  have ifStep : step (time + 1) afterFlag = .inr afterIf := by
    simp [step, afterFlag, afterIf, cacheMachine, targetStepWithTerminal,
      missBody, valueIndex]
  have afterIfAt : atTime step start (time + 2) = .inr afterIf := by
    simpa [step, flagIndex, valueIndex, missBody, afterIf, Nat.add_assoc] using
      cache_atTime_step afterFlagAt ifStep
  simpa [step, missBody, valueIndex, flagIndex] using afterIfAt

/-- Continue from the cacheSet call after an arbitrary effectful evaluator.
Only the existence of the two declared cache globals is required from its
output store. The host call starts at that store and publication writes both
globals over its result. -/
theorem cacheMiss_publishAfterEvaluator
    {isAtomic : Wasm.Instruction → Bool}
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    {source : Fir.Wasm.Module} {spell : Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (isAtomicGet : ∀ i, isAtomic (.globalGet i) = true)
    (isAtomicSet : ∀ i, isAtomic (.globalSet i) = true)
    (isAtomicConst : isAtomic (.const 1) = true)
    {name : Name} {kind : AbiKind} {slot : Nat}
    {cacheSetId : Nat} {physical : Wasm.Value}
    {afterEval afterCache : Wasm.Store Host}
    {start : StructuredWasmState Host} {locals : Wasm.Locals}
    {rest : Wasm.Program} {callerFrames : List StructuredWasmFrame}
    {value oldFlag : Wasm.Value} {time : Nat}
    (called : callIndex? source (.runtime (.cacheSet name kind)) = some cacheSetId)
    (selected : FirTalos.Concrete.hostFn? (.cacheSet name kind) =
      some (cacheSetFn name kind))
    (operation : cacheSetStep name kind afterEval [physical] =
      .Return [physical] afterCache)
    (valueCell : afterEval.globals.globals[2 * slot + 1]? = some value)
    (flagCell : afterEval.globals.globals[2 * slot]? = some oldFlag)
    (reached : atTime
      (cacheMachine isAtomic trace terminal classify target.wasmModule hosts.env)
      start time =
      .inr ⟨afterEval,
        .running {locals with values := physical :: locals.values}
          (.call cacheSetId :: .globalSet (2 * slot + 1) :: .const 1 ::
            .globalSet (2 * slot) :: []),
        .label 0 locals.values (.globalGet (2 * slot + 1) :: rest) :: callerFrames⟩) :
    atTime
      (cacheMachine isAtomic trace terminal classify target.wasmModule hosts.env)
      start (time + 6) =
      .inr ⟨writeWasmGlobal
        (writeWasmGlobal afterCache (2 * slot + 1) physical)
        (2 * slot) (.i32 1),
        .running {locals with values := physical :: locals.values} rest, callerFrames⟩ := by
  let step := cacheMachine isAtomic trace terminal classify target.wasmModule hosts.env
  let valueIndex := 2 * slot + 1
  let flagIndex := 2 * slot
  let branchFrames :=
    .label 0 locals.values (.globalGet valueIndex :: rest) :: callerFrames
  let afterCacheResult : StructuredWasmState Host :=
    ⟨afterCache,
      .running {locals with values := physical :: locals.values}
        (.globalSet valueIndex :: .const 1 :: .globalSet flagIndex :: []), branchFrames⟩
  let valueStore := writeWasmGlobal afterCache valueIndex physical
  let afterValue : StructuredWasmState Host :=
    ⟨valueStore, .running locals (.const 1 :: .globalSet flagIndex :: []), branchFrames⟩
  let afterConst : StructuredWasmState Host :=
    ⟨valueStore,
      .running {locals with values := .i32 1 :: locals.values} (.globalSet flagIndex :: []), branchFrames⟩
  let publishedStore := writeWasmGlobal valueStore flagIndex (.i32 1)
  let afterPublished : StructuredWasmState Host :=
    ⟨publishedStore, .running locals [], branchFrames⟩
  let afterLoad : StructuredWasmState Host :=
    ⟨publishedStore, .running {locals with values := physical :: locals.values} rest, callerFrames⟩
  have cacheFacts := return_step
    (isAtomic := isAtomic) (trace := trace) (terminal := terminal) (classify := classify)
    (adapted := adapted) (resolved := resolved) (called := called) (selected := selected)
    (op := .cacheSet name kind) (id := cacheSetId)
    (hf := cacheSetFn name kind) (initial := afterEval) (final := afterCache)
    (args := [physical]) (results := [physical])
    (params := by rfl) (output := by rfl)
    (invoke := by simpa [cacheSetFn] using operation)
    (ls := locals) (below := locals.values)
    (rest := [.globalSet valueIndex, .const 1, .globalSet flagIndex])
    (frames := branchFrames)
  have cacheStep : step time
      ⟨afterEval,
        .running {locals with values := physical :: locals.values}
          (.call cacheSetId :: .globalSet valueIndex :: .const 1 :: .globalSet flagIndex :: []),
        branchFrames⟩ =
      .inr afterCacheResult := by
    have h := cacheFacts.2 time
    simpa [step, cacheMachine, afterCacheResult, valueIndex, flagIndex] using h
  have cacheAt : atTime step start (time + 1) = .inr afterCacheResult :=
    cache_atTime_step reached cacheStep
  have valueFound : afterCache.globals.globals[valueIndex]? = some value := by
    rw [cacheSetStep_preserves_globals operation]
    simpa [valueIndex] using valueCell
  have valueStep : step (time + 1) afterCacheResult = .inr afterValue := by
    simpa [step, cacheMachine, afterCacheResult, afterValue, valueIndex] using
      (cache_atomic_set (isAtomic := isAtomic) trace terminal classify
        target.wasmModule hosts.env (isAtomicSet valueIndex) valueFound)
  have valueAt : atTime step start (time + 2) = .inr afterValue :=
    cache_atTime_step cacheAt valueStep
  have constStep : step (time + 2) afterValue = .inr afterConst := by
    simpa [step, cacheMachine, afterValue, afterConst, flagIndex] using
      (cache_atomic_const_one (isAtomic := isAtomic) trace terminal classify
        target.wasmModule hosts.env isAtomicConst)
  have constAt : atTime step start (time + 3) = .inr afterConst :=
    cache_atTime_step valueAt constStep
  have oldFlagAfterCache : afterCache.globals.globals[flagIndex]? = some oldFlag := by
    rw [cacheSetStep_preserves_globals operation]
    simpa [flagIndex] using flagCell
  have oldFlagAfterValue : valueStore.globals.globals[flagIndex]? = some oldFlag := by
    change (writeWasmGlobal afterCache valueIndex physical).globals.globals[flagIndex]? =
      some oldFlag
    rw [writeWasmGlobal_get_ne (by simp [valueIndex, flagIndex])]
    exact oldFlagAfterCache
  have publishStep : step (time + 3) afterConst = .inr afterPublished := by
    simpa [step, cacheMachine, afterConst, afterPublished, valueStore,
      publishedStore, flagIndex] using
      (cache_atomic_set (isAtomic := isAtomic) trace terminal classify
        target.wasmModule hosts.env (isAtomicSet flagIndex) oldFlagAfterValue)
  have publishedAt : atTime step start (time + 4) = .inr afterPublished :=
    cache_atTime_step constAt publishStep
  have valuePublished : publishedStore.globals.globals[valueIndex]? = some physical := by
    change (writeWasmGlobal valueStore flagIndex (.i32 1)).globals.globals[valueIndex]? =
      some physical
    rw [writeWasmGlobal_get_ne (by simp [valueIndex, flagIndex])]
    change (writeWasmGlobal afterCache valueIndex physical).globals.globals[valueIndex]? =
      some physical
    exact writeWasmGlobal_get_self valueFound
  let afterLabel : StructuredWasmState Host :=
    ⟨publishedStore, .running locals (.globalGet valueIndex :: rest), callerFrames⟩
  have labelStep : step (time + 4) afterPublished = .inr afterLabel := by
    simp [step, afterPublished, afterLabel, branchFrames, cacheMachine,
      targetStepWithTerminal]
  have labelAt : atTime step start (time + 5) = .inr afterLabel :=
    cache_atTime_step publishedAt labelStep
  have loadStep : step (time + 5) afterLabel = .inr afterLoad := by
    simpa [step, afterLabel, afterLoad, cacheMachine, valueIndex] using
      (cache_atomic_get (isAtomic := isAtomic) trace terminal classify
        target.wasmModule hosts.env (isAtomicGet valueIndex) valuePublished)
  have finalAt : atTime step start (time + 6) = .inr afterLoad :=
    cache_atTime_step labelAt loadStep
  simpa [step, valueIndex, flagIndex, afterLoad, publishedStore, valueStore,
    Nat.add_assoc] using finalAt

end FirTalos.HostedSteps
