module

public import FirTalos.HostedSteps
public import FirTalos.HostedCacheState

/-!
# Executable steps of a generated lazy cache load

These lemmas expose the concrete target steps for the cache branch emitted by
`CachedExport.loadBody` and `compileLetValue_fap_cached`. The atomic policy is
an argument so the global operations can be admitted by the shared hosted
machine without changing this proof's statement.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.Compiler
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine

variable {E R : Type}

/-- The same return and trap boundary as `returnMachine`, with the accepted
atomic instruction policy exposed to the caller. -/
def cacheMachine
    (isAtomic : Wasm.Instruction → Bool)
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (module : Wasm.Module) (env : Wasm.HostEnv Host) :=
  targetStepWithTerminal isAtomic trace terminal classify module env

private theorem cache_atTime_step
    {step : Nat → StructuredWasmState Host →
      Sum (Behavior E R ExhaustionWitness) (StructuredWasmState Host)}
    {start : StructuredWasmState Host} {n : Nat}
    {before after : StructuredWasmState Host}
    (reached : atTime step start n = .inr before)
    (next : step n before = .inr after) :
    atTime step start (n + 1) = .inr after := by
  simp only [atTime_succ, reached, next]

private theorem cache_atomic_get
    {isAtomic : Wasm.Instruction → Bool}
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    {index : Nat} {store : Wasm.Store Host} {locals : Wasm.Locals}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    {value : Wasm.Value} {n : Nat}
    (atomic : isAtomic (.globalGet index) = true)
    (found : store.globals.globals[index]? = some value) :
    targetStepWithTerminal isAtomic trace terminal classify module env n
      ⟨store, .running locals (.globalGet index :: rest), frames⟩ =
      .inr ⟨store, .running {locals with values := value :: locals.values} rest, frames⟩ := by
  simp [targetStepWithTerminal, atomic, Wasm.execOne.eq_def, found]

private theorem cache_atomic_set
    {isAtomic : Wasm.Instruction → Bool}
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    {index : Nat} {store : Wasm.Store Host} {locals : Wasm.Locals}
    {below : List Wasm.Value} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {value old : Wasm.Value} {n : Nat}
    (atomic : isAtomic (.globalSet index) = true)
    (found : store.globals.globals[index]? = some old) :
    targetStepWithTerminal isAtomic trace terminal classify module env n
      ⟨store, .running {locals with values := value :: below} (.globalSet index :: rest), frames⟩ =
      .inr ⟨writeWasmGlobal store index value,
        .running {locals with values := below} rest, frames⟩ := by
  simp [targetStepWithTerminal, atomic, Wasm.execOne.eq_def, found,
    writeWasmGlobal]

private theorem cache_atomic_const_one
    {isAtomic : Wasm.Instruction → Bool}
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    {store : Wasm.Store Host} {locals : Wasm.Locals}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame} {n : Nat}
    (atomic : isAtomic (.const 1) = true) :
    targetStepWithTerminal isAtomic trace terminal classify module env n
      ⟨store, .running locals (.const 1 :: rest), frames⟩ =
      .inr ⟨store, .running {locals with values := .i32 1 :: locals.values} rest, frames⟩ := by
  simp [targetStepWithTerminal, atomic, Wasm.execOne.eq_def]

private theorem cacheSetStep_preserves_globals
    {name : Name} {kind : AbiKind} {store after : Wasm.Store Host}
    {physical : Wasm.Value}
    (operation : cacheSetStep name kind store [physical] =
      .Return [physical] after) :
    after.globals.globals = store.globals.globals := by
  unfold cacheSetStep at operation
  cases decoded : decodePhysicalLane kind physical with
  | error failure => simp [decoded, trap] at operation
  | ok lane =>
    cases written : (clearFailure store).host.runtime.writeGlobal name kind lane
        (clearFailure store).host.closureDescriptors with
    | error failure => simp [decoded, written, trap] at operation
    | ok runtime =>
      simp only [decoded, written] at operation
      have same : replaceRuntime (clearFailure store) runtime = after := by
        injection operation
      subst after
      rfl

/-- A hit executes the flag read, chooses the empty then arm, pops its label,
and loads the cached physical value. -/
theorem cachedLoad_hit_result
    {isAtomic : Wasm.Instruction → Bool}
    (trace : Wasm.Store Host → Array E)
    (terminal : Wasm.Store Host → List Wasm.Value → Behavior E R ExhaustionWitness)
    (classify : Nat → Wasm.Store Host → Behavior E R ExhaustionWitness)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    (atomicGet : ∀ i, isAtomic (.globalGet i) = true)
    {slot : Nat} {store : Wasm.Store Host} {locals : Wasm.Locals}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    {physical : Wasm.Value} {time : Nat} {start : StructuredWasmState Host}
    {evaluatorId cacheSetId : Nat}
    (flag : store.globals.globals[2 * slot]? = some (.i32 1))
    (value : store.globals.globals[2 * slot + 1]? = some physical)
    (reached : atTime
      (cacheMachine isAtomic trace terminal classify module env) start time =
      .inr ⟨store, .running locals
        (.globalGet (2 * slot) ::
          .iff 0 0 []
            [.call evaluatorId, .call cacheSetId, .globalSet (2 * slot + 1),
              .const 1, .globalSet (2 * slot)] ::
          .globalGet (2 * slot + 1) :: rest), frames⟩) :
    atTime
      (cacheMachine isAtomic trace terminal classify module env) start (time + 4) =
      .inr ⟨store, .running {locals with values := physical :: locals.values}
        rest, frames⟩ := by
  let step := cacheMachine isAtomic trace terminal classify module env
  let entry : StructuredWasmState Host :=
    ⟨store, .running locals
      (.globalGet (2 * slot) ::
        .iff 0 0 []
          [.call evaluatorId, .call cacheSetId, .globalSet (2 * slot + 1),
            .const 1, .globalSet (2 * slot)] ::
        .globalGet (2 * slot + 1) :: rest), frames⟩
  let afterFlag : StructuredWasmState Host :=
    ⟨store, .running {locals with values := .i32 1 :: locals.values}
      (.iff 0 0 []
        [.call evaluatorId, .call cacheSetId, .globalSet (2 * slot + 1),
          .const 1, .globalSet (2 * slot)] ::
       .globalGet (2 * slot + 1) :: rest), frames⟩
  let afterIf : StructuredWasmState Host :=
    ⟨store, .running locals [],
      .label 0 locals.values (.globalGet (2 * slot + 1) :: rest) :: frames⟩
  let afterLabel : StructuredWasmState Host :=
    ⟨store, .running locals (.globalGet (2 * slot + 1) :: rest), frames⟩
  have flagStep : step time entry = .inr afterFlag := by
    simpa [step, entry, afterFlag, cacheMachine] using
      (cache_atomic_get (isAtomic := isAtomic) trace terminal classify module env
        (atomicGet (2 * slot)) flag)
  have afterFlagAt : atTime step start (time + 1) = .inr afterFlag := by
    simpa [step, entry, afterFlag] using cache_atTime_step reached flagStep
  have ifStep : step (time + 1) afterFlag = .inr afterIf := by
    simp [step, afterFlag, afterIf, cacheMachine, targetStepWithTerminal]
  have afterIfAt : atTime step start (time + 2) = .inr afterIf := by
    simpa [step, entry, afterIf, Nat.add_assoc] using
      cache_atTime_step afterFlagAt ifStep
  have labelStep : step (time + 2) afterIf = .inr afterLabel := by
    simp [step, afterIf, afterLabel, cacheMachine, targetStepWithTerminal]
  have afterLabelAt : atTime step start (time + 3) = .inr afterLabel := by
    simpa [step, entry, afterLabel, Nat.add_assoc] using
      cache_atTime_step afterIfAt labelStep
  have valueStep : step (time + 3) afterLabel =
      .inr ⟨store, .running {locals with values := physical :: locals.values} rest, frames⟩ := by
    simpa [step, afterLabel, cacheMachine] using
      (cache_atomic_get (isAtomic := isAtomic) trace terminal classify module env
        (atomicGet (2 * slot + 1)) value)
  simpa [step, entry, Nat.add_assoc] using
    cache_atTime_step afterLabelAt valueStep

/-- A cache miss executes the generated evaluator segment, calls the actual
resolved `cacheSet` host, publishes the returned physical value and flag to
their Wasm globals, pops the branch label, and loads the published value.
The evaluator premise preserves its store exactly; its duration is the
compiler's `1 + 2 * count + 3` segment. -/
theorem cachedLoad_miss_result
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
    {evaluatorId cacheSetId : Nat} {physical : Wasm.Value}
    {initialStore afterCache : Wasm.Store Host}
    {start : StructuredWasmState Host} {locals : Wasm.Locals}
    {rest : Wasm.Program} {frames : List StructuredWasmFrame}
    {count time : Nat}
    (flag : initialStore.globals.globals[2 * slot]? = some (.i32 0))
    (valueSlot : initialStore.globals.globals[2 * slot + 1]? = some value)
    (called : callIndex? source (.runtime (.cacheSet name kind)) = some cacheSetId)
    (selected : FirTalos.Concrete.hostFn? (.cacheSet name kind) =
      some (cacheSetFn name kind))
    (operation : cacheSetStep name kind initialStore [physical] =
      .Return [physical] afterCache)
    (reached : atTime
      (cacheMachine isAtomic trace terminal classify target.wasmModule hosts.env)
      start time =
      .inr ⟨initialStore, .running locals
        (.globalGet (2 * slot) ::
          .iff 0 0 []
            [.call evaluatorId, .call cacheSetId,
              .globalSet (2 * slot + 1), .const 1, .globalSet (2 * slot)] ::
          .globalGet (2 * slot + 1) :: rest), frames⟩)
    (evaluator : ∀ (n : Nat) (wholeStart : StructuredWasmState Host)
      (evalLocals : Wasm.Locals) (evalRest : Wasm.Program)
      (evalFrames : List StructuredWasmFrame) (evalStore : Wasm.Store Host),
      atTime
        (cacheMachine isAtomic trace terminal classify target.wasmModule hosts.env)
        wholeStart n =
        .inr ⟨evalStore, .running evalLocals (.call evaluatorId :: evalRest), evalFrames⟩ →
      atTime
        (cacheMachine isAtomic trace terminal classify target.wasmModule hosts.env)
        wholeStart (n + (1 + 2 * count + 3)) =
        .inr ⟨evalStore,
          .running {evalLocals with values := physical :: evalLocals.values}
            evalRest, evalFrames⟩) :
    atTime
      (cacheMachine isAtomic trace terminal classify target.wasmModule hosts.env)
      start (time + (1 + 2 * count + 3) + 8) =
      .inr ⟨writeWasmGlobal
        (writeWasmGlobal afterCache (2 * slot + 1) physical)
        (2 * slot) (.i32 1),
        .running {locals with values := physical :: locals.values} rest,
        frames⟩ := by
  let step := cacheMachine isAtomic trace terminal classify target.wasmModule hosts.env
  let duration := 1 + 2 * count + 3
  let valueIndex := 2 * slot + 1
  let flagIndex := 2 * slot
  let missBody : Wasm.Program :=
    [.call evaluatorId, .call cacheSetId, .globalSet valueIndex,
      .const 1, .globalSet flagIndex]
  let evalRest : Wasm.Program :=
    [.call cacheSetId, .globalSet valueIndex, .const 1, .globalSet flagIndex]
  let branchFrames :=
    .label 0 locals.values (.globalGet valueIndex :: rest) :: frames
  let afterFlag : StructuredWasmState Host :=
    ⟨initialStore, .running {locals with values := .i32 0 :: locals.values}
      (.iff 0 0 [] missBody :: .globalGet valueIndex :: rest), frames⟩
  let afterIf : StructuredWasmState Host :=
    ⟨initialStore, .running locals missBody, branchFrames⟩
  let evalResult : StructuredWasmState Host :=
    ⟨initialStore,
      .running {locals with values := physical :: locals.values}
        (.call cacheSetId :: .globalSet valueIndex :: .const 1 ::
          .globalSet flagIndex :: []), branchFrames⟩
  let cacheResult : StructuredWasmState Host :=
    ⟨afterCache,
      .running {locals with values := physical :: locals.values}
        (.globalSet valueIndex :: .const 1 :: .globalSet flagIndex :: []),
      branchFrames⟩
  let valueStore := writeWasmGlobal afterCache valueIndex physical
  let afterValue : StructuredWasmState Host :=
    ⟨valueStore, .running locals (.const 1 :: .globalSet flagIndex :: []),
      branchFrames⟩
  let afterConst : StructuredWasmState Host :=
    ⟨valueStore,
      .running {locals with values := .i32 1 :: locals.values}
        (.globalSet flagIndex :: []), branchFrames⟩
  let publishedStore := writeWasmGlobal valueStore flagIndex (.i32 1)
  let afterPublished : StructuredWasmState Host :=
    ⟨publishedStore, .running locals [], branchFrames⟩
  let afterLabel : StructuredWasmState Host :=
    ⟨publishedStore, .running locals (.globalGet valueIndex :: rest), frames⟩
  have flagStep : step time
      ⟨initialStore, .running locals
        (.globalGet flagIndex :: .iff 0 0 [] missBody ::
          .globalGet valueIndex :: rest), frames⟩ = .inr afterFlag := by
    simpa [step, afterFlag, cacheMachine, flagIndex] using
      (cache_atomic_get (isAtomic := isAtomic) trace terminal classify
        target.wasmModule hosts.env (isAtomicGet flagIndex) flag)
  have afterFlagAt : atTime step start (time + 1) = .inr afterFlag := by
    simpa [step, flagIndex, valueIndex, missBody] using
      cache_atTime_step reached flagStep
  have ifStep : step (time + 1) afterFlag = .inr afterIf := by
    simp [step, afterFlag, afterIf, cacheMachine, targetStepWithTerminal,
      missBody, branchFrames, valueIndex]
  have afterIfAt : atTime step start (time + 2) = .inr afterIf := by
    simpa [step, flagIndex, valueIndex, missBody, branchFrames, Nat.add_assoc] using
      cache_atTime_step afterFlagAt ifStep
  have evaluatorAt : atTime step start (time + 2 + duration) = .inr evalResult := by
    have ev := evaluator (time + 2) start locals evalRest branchFrames initialStore
      (by simpa [step, afterIf, missBody, evalRest, valueIndex, flagIndex] using afterIfAt)
    simpa [step, evalResult, duration, evalRest, branchFrames] using ev
  have evalOp : (.cacheSet name kind : RuntimeOp).signature.params.size = 1 := by
    rfl
  have evalOut : (.cacheSet name kind : RuntimeOp).signature.results.size = 1 := by
    rfl
  have cacheFacts := return_step
    (isAtomic := isAtomic) (trace := trace) (terminal := terminal) (classify := classify)
    (adapted := adapted) (resolved := resolved) (called := called) (selected := selected)
    (op := .cacheSet name kind) (id := cacheSetId)
    (hf := cacheSetFn name kind) (initial := initialStore) (final := afterCache)
    (args := [physical]) (results := [physical])
    (params := by simp [evalOp]) (output := by simp [evalOut])
    (invoke := by simpa [cacheSetFn] using operation)
    (ls := locals) (below := locals.values)
    (rest := [.globalSet valueIndex, .const 1, .globalSet flagIndex])
    (frames := branchFrames)
  have cacheStep : step (time + 2 + duration) evalResult = .inr cacheResult := by
    have h := cacheFacts.2 (time + 2 + duration)
    simpa [step, cacheMachine, evalResult, cacheResult, valueIndex, flagIndex,
      evalRest, branchFrames] using h
  have cacheAt : atTime step start ((time + 2 + duration) + 1) = .inr cacheResult :=
    cache_atTime_step evaluatorAt cacheStep
  have valueFound : afterCache.globals.globals[valueIndex]? = some value := by
    rw [cacheSetStep_preserves_globals operation]
    simpa [valueIndex] using valueSlot
  have valueStep : step ((time + 2 + duration) + 1) cacheResult =
      .inr afterValue := by
    simpa [step, cacheMachine, cacheResult, afterValue, valueIndex] using
      (cache_atomic_set (isAtomic := isAtomic) trace terminal classify
        target.wasmModule hosts.env (isAtomicSet valueIndex) valueFound)
  have valueAt : atTime step start ((time + 2 + duration) + 2) = .inr afterValue :=
    cache_atTime_step cacheAt valueStep
  have constStep : step ((time + 2 + duration) + 2) afterValue = .inr afterConst := by
    simpa [step, cacheMachine, afterValue, afterConst, flagIndex] using
      (cache_atomic_const_one (isAtomic := isAtomic) trace terminal classify
        target.wasmModule hosts.env isAtomicConst)
  have constAt : atTime step start ((time + 2 + duration) + 3) = .inr afterConst :=
    cache_atTime_step valueAt constStep
  have flagStep' : step ((time + 2 + duration) + 3) afterConst =
      .inr afterPublished := by
    have oldFlag : valueStore.globals.globals[flagIndex]? = some (.i32 0) := by
      change (writeWasmGlobal afterCache valueIndex physical).globals.globals[flagIndex]? =
        some (.i32 0)
      rw [writeWasmGlobal_get_ne (by simp [valueIndex, flagIndex])]
      rw [cacheSetStep_preserves_globals operation]
      simpa [flagIndex] using flag
    simpa [step, cacheMachine, afterConst, afterPublished, valueStore,
      publishedStore, flagIndex] using
      (cache_atomic_set (isAtomic := isAtomic) trace terminal classify
        target.wasmModule hosts.env (isAtomicSet flagIndex) oldFlag)
  have publishedAt : atTime step start ((time + 2 + duration) + 4) =
      .inr afterPublished := cache_atTime_step constAt flagStep'
  have labelStep : step ((time + 2 + duration) + 4) afterPublished =
      .inr afterLabel := by
    simp [step, afterPublished, afterLabel, branchFrames, cacheMachine,
      targetStepWithTerminal]
  have labelAt : atTime step start ((time + 2 + duration) + 5) = .inr afterLabel :=
    cache_atTime_step publishedAt labelStep
  have publishedValue : publishedStore.globals.globals[valueIndex]? = some physical := by
    change (writeWasmGlobal valueStore flagIndex (.i32 1)).globals.globals[valueIndex]? =
      some physical
    rw [writeWasmGlobal_get_ne (by simp [valueIndex, flagIndex])]
    change (writeWasmGlobal afterCache valueIndex physical).globals.globals[valueIndex]? =
      some physical
    exact writeWasmGlobal_get_self valueFound
  have loadStep : step ((time + 2 + duration) + 5) afterLabel =
      .inr ⟨publishedStore,
        .running {locals with values := physical :: locals.values} rest, frames⟩ := by
    simpa [step, afterLabel, cacheMachine, valueIndex] using
      (cache_atomic_get (isAtomic := isAtomic) trace terminal classify
        target.wasmModule hosts.env (isAtomicGet valueIndex) publishedValue)
  have finalAt : atTime step start ((time + 2 + duration) + 6) =
      .inr ⟨publishedStore,
        .running {locals with values := physical :: locals.values} rest, frames⟩ :=
    cache_atTime_step labelAt loadStep
  have durationEq : time + duration + 8 = (time + 2 + duration) + 6 := by
    omega
  simpa [step, duration, durationEq, publishedStore, valueStore, valueIndex, flagIndex]
    using finalAt

end FirTalos.HostedSteps
