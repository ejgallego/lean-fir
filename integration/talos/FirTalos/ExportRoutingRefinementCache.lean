module

public import Batteries.Tactic.OpenPrivate
public import FirTalos.ExportRoutingRefinementPlan
public import FirTalos.HostedCacheStep
public import FirTalos.HostedExecution
import all FirTalos.HostedCacheStep

/-!
# Executable lazy routing cache guards

Expose the actual hosted steps of a routed cache wrapper. A hit returns the
stored value. A miss enters the original evaluator with its publication
continuation installed, and a later successful evaluation is published value
first and initialized flag second.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Emit.CachedExport
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine
open FirTalos.HostedSteps
open FirTalos.HostedTrace

open private cache_atTime_step cache_atomic_get cache_atomic_set cache_atomic_const_one
  cacheSetStep_preserves_globals from FirTalos.HostedCacheStep

private theorem step_atTime
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {module : Wasm.Module} {env : Wasm.HostEnv Host}
    {start before after : StructuredWasmState Host} {time : Nat}
    (reached : atTime (returnMachine cache trap module env) start time = .inr before)
    (next : returnMachine cache trap module env time before = .inr after) :
    atTime (returnMachine cache trap module env) start (time + 1) = .inr after := by
  simp only [atTime_succ, reached, next]

/-- The hit path for a routed nullary wrapper returns the cached physical
value after five target steps. The store and any enclosing frames survive. -/
theorem Slot.entry_hit
    (s : Slot) (cache : CacheProjection)
    (trap : Nat → Wasm.Store Host → HostedOutcome)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    {start : StructuredWasmState Host} {store : Wasm.Store Host}
    {locals : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {time : Nat}
    {flag : UInt32} {value : Wasm.Value}
    (empty : locals.values = [])
    (nonzero : flag ≠ 0)
    (flagPresent : store.globals.globals[2 * s.slot]? = some (.i32 flag))
    (valuePresent : store.globals.globals[2 * s.slot + 1]? = some value)
    (reached : atTime (returnMachine cache trap module env) start time = .inr
      ⟨store, .running locals
        (.globalGet (2 * s.slot) ::
          .iff 0 0 []
            (.call (module.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩) :
    atTime (returnMachine cache trap module env) start (time + 5) =
      .inr ⟨store, .returning [value], frames⟩ := by
  let afterFlag : StructuredWasmState Host :=
    ⟨store, .running {locals with values := .i32 flag :: []}
      (.iff 0 0 [] (.call (module.imports.length + s.evaluator) :: s.publish) ::
        .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩
  let afterIf : StructuredWasmState Host :=
    ⟨store, .running locals [],
      .label 0 [] (.globalGet (2 * s.slot + 1) :: .ret :: rest) :: frames⟩
  let afterLabel : StructuredWasmState Host :=
    ⟨store, .running locals (.globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩
  let afterValue : StructuredWasmState Host :=
    ⟨store, .running {locals with values := value :: []} (.ret :: rest), frames⟩
  have flagStep : returnMachine cache trap module env time
      ⟨store, .running locals
        (.globalGet (2 * s.slot) ::
          .iff 0 0 [] (.call (module.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩ = .inr afterFlag := by
    change targetStepWithTerminal hostedAtomic (fun st : Wasm.Store Host => st.host.runtime.trace)
      (readReturn cache) (classifyHeapTrap (viewEvents id) trap) module env time
      ⟨store, .running locals
        (.globalGet (2 * s.slot) ::
          .iff 0 0 [] (.call (module.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩ = .inr afterFlag
    simpa [afterFlag, empty] using
      (cache_atomic_get (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        (module := module) (env := env) (index := 2 * s.slot) (store := store)
        (locals := locals) (rest := .iff 0 0 []
          (.call (module.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest)
        (frames := frames) (value := .i32 flag) (n := time) rfl flagPresent)
  have afterFlagAt : atTime (returnMachine cache trap module env) start (time + 1) =
      .inr afterFlag := step_atTime reached flagStep
  have ifStep : returnMachine cache trap module env (time + 1) afterFlag = .inr afterIf := by
    cases locals
    simp_all [returnMachine, targetStepWithTerminal, afterFlag, afterIf]
  have afterIfAt : atTime (returnMachine cache trap module env) start (time + 2) =
      .inr afterIf := step_atTime afterFlagAt ifStep
  have labelStep : returnMachine cache trap module env (time + 2) afterIf = .inr afterLabel := by
    cases locals
    simp_all [returnMachine, targetStepWithTerminal, afterIf, afterLabel]
  have afterLabelAt : atTime (returnMachine cache trap module env) start (time + 3) =
      .inr afterLabel := step_atTime afterIfAt labelStep
  have valueStep : returnMachine cache trap module env (time + 3) afterLabel =
      .inr afterValue := by
    change targetStepWithTerminal hostedAtomic (fun st : Wasm.Store Host => st.host.runtime.trace)
      (readReturn cache) (classifyHeapTrap (viewEvents id) trap) module env (time + 3)
      afterLabel = .inr afterValue
    simpa [afterLabel, afterValue, empty] using
      (cache_atomic_get (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        (module := module) (env := env) (index := 2 * s.slot + 1) (store := store)
        (locals := locals) (rest := .ret :: rest) (frames := frames) (value := value)
        (n := time + 3) rfl valuePresent)
  have afterValueAt : atTime (returnMachine cache trap module env) start (time + 4) =
      .inr afterValue := step_atTime afterLabelAt valueStep
  have retStep : returnMachine cache trap module env (time + 4) afterValue =
      .inr ⟨store, .returning [value], frames⟩ := by
    cases locals
    simp_all [returnMachine, targetStepWithTerminal, afterValue]
  simpa [Nat.add_assoc] using step_atTime afterValueAt retStep

/-- A zero flag reaches the original evaluator in three target steps. The
machine pushes the evaluator's publication continuation and the miss label;
the evaluator's body is otherwise unrestricted. -/
theorem Slot.entry_miss_to_evaluator
    (s : Slot) (cache : CacheProjection)
    (trap : Nat → Wasm.Store Host → HostedOutcome)
    (module : Wasm.Module) (env : Wasm.HostEnv Host)
    {start : StructuredWasmState Host} {store : Wasm.Store Host}
    {locals : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {time : Nat}
    {f : Wasm.Function}
    (evaluatorRow : module.funcs[s.evaluator]? = some f)
    (params : f.params = [])
    (results : f.results = [abiKind s.kind])
    (flagPresent : store.globals.globals[2 * s.slot]? = some (.i32 0))
    (reached : atTime (returnMachine cache trap module env) start time = .inr
      ⟨store, .running locals
        (.globalGet (2 * s.slot) ::
          .iff 0 0 []
            (.call (module.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩) :
    atTime (returnMachine cache trap module env) start (time + 3) =
      .inr ⟨store, .running (f.toLocals []) f.body,
        .call 1 locals.values locals s.publish ::
        .label 0 locals.values (s.read ++ rest) :: frames⟩ := by
  let afterFlag : StructuredWasmState Host :=
    ⟨store, .running {locals with values := .i32 0 :: locals.values}
      (.iff 0 0 [] (.call (module.imports.length + s.evaluator) :: s.publish) ::
        .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩
  let afterIf : StructuredWasmState Host :=
    ⟨store, .running locals (.call (module.imports.length + s.evaluator) :: s.publish),
      .label 0 locals.values (s.read ++ rest) :: frames⟩
  let evalAfter : StructuredWasmState Host :=
    ⟨store, .running (f.toLocals []) f.body,
      .call 1 locals.values locals s.publish ::
      .label 0 locals.values (s.read ++ rest) :: frames⟩
  have flagStep : returnMachine cache trap module env time
      ⟨store, .running locals
        (.globalGet (2 * s.slot) ::
          .iff 0 0 [] (.call (module.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩ = .inr afterFlag := by
    change targetStepWithTerminal hostedAtomic (fun st : Wasm.Store Host => st.host.runtime.trace)
      (readReturn cache) (classifyHeapTrap (viewEvents id) trap) module env time
      ⟨store, .running locals
        (.globalGet (2 * s.slot) ::
          .iff 0 0 [] (.call (module.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest), frames⟩ = .inr afterFlag
    simpa [afterFlag] using
      (cache_atomic_get (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        (module := module) (env := env) (index := 2 * s.slot) (store := store)
        (locals := locals) (rest := .iff 0 0 []
          (.call (module.imports.length + s.evaluator) :: s.publish) ::
          .globalGet (2 * s.slot + 1) :: .ret :: rest)
        (frames := frames) (value := .i32 0) rfl flagPresent)
  have afterFlagAt : atTime (returnMachine cache trap module env) start (time + 1) =
      .inr afterFlag := step_atTime reached flagStep
  have ifStep : returnMachine cache trap module env (time + 1) afterFlag = .inr afterIf := by
    cases locals with
    | mk params localValues stack =>
      simp [returnMachine, targetStepWithTerminal, afterFlag, afterIf, Slot.read]
  have afterIfAt : atTime (returnMachine cache trap module env) start (time + 2) =
      .inr afterIf := step_atTime afterFlagAt ifStep
  have funcResults : f.results.length = 1 := by simp [results]
  have callStep : returnMachine cache trap module env (time + 2) afterIf = .inr evalAfter := by
    change targetStepWithTerminal hostedAtomic (fun st : Wasm.Store Host => st.host.runtime.trace)
      (readReturn cache) (classifyHeapTrap (viewEvents id) trap) module env (time + 2)
      afterIf = .inr evalAfter
    simp [targetStepWithTerminal, afterIf, evalAfter, evaluatorRow,
      funcResults, params, Wasm.Function.toLocals, Wasm.Function.numParams]
  have afterCallAt : atTime (returnMachine cache trap module env) start (time + 3) =
      .inr evalAfter := step_atTime afterIfAt callStep
  simpa [evalAfter, Nat.add_assoc] using afterCallAt

/-- After any evaluator has returned a value to the miss continuation, a
successful resolved cacheSet is followed by value publication, then flag
publication, then the wrapper's read and return. No property of the evaluator
body or its execution prefix is required. -/
theorem Slot.publish_after_evaluator_return
    (s : Slot) (cache : CacheProjection)
    (trap : Nat → Wasm.Store Host → HostedOutcome)
    {source : Fir.Wasm.Module} {spell : Name → String}
    {target : AdaptedModule} {hosts : FirTalos.Concrete.ResolvedHosts}
    (adapted : adapt source spell = .ok target)
    (resolved : FirTalos.Concrete.resolveHosts source = .ok hosts)
    (called : callIndex? source (.runtime (.cacheSet s.name s.kind)) = some s.mark)
    {start : StructuredWasmState Host} {store afterCacheStore : Wasm.Store Host}
    {locals : Wasm.Locals} {rest : Wasm.Program}
    {frames : List StructuredWasmFrame} {time : Nat} {physical : Wasm.Value}
    {valueCellValue flagCellValue : Wasm.Value}
    (valueCell : store.globals.globals[2 * s.slot + 1]? = some valueCellValue)
    (flagCell : store.globals.globals[2 * s.slot]? = some flagCellValue)
    (operation : cacheSetStep s.name s.kind store [physical] =
      .Return [physical] afterCacheStore)
    (reached : atTime (returnMachine cache trap target.wasmModule hosts.env) start time = .inr
      ⟨store, .returning [physical],
        .call 1 [] locals s.publish :: .label 0 [] (s.read ++ rest) :: frames⟩) :
    atTime (returnMachine cache trap target.wasmModule hosts.env) start (time + 8) =
      .inr ⟨writeWasmGlobal
        (writeWasmGlobal afterCacheStore (2 * s.slot + 1) physical)
        (2 * s.slot) (.i32 1),
        .returning [physical], frames⟩ := by
  let valueIndex := 2 * s.slot + 1
  let flagIndex := 2 * s.slot
  let readRest := s.read ++ rest
  let branchFrames := .label 0 [] readRest :: frames
  let publishRest : Wasm.Program :=
    [.globalSet valueIndex, .const 1, .globalSet flagIndex]
  let afterEvaluatorReturn : StructuredWasmState Host :=
    ⟨store, .running {locals with values := [physical]} s.publish, branchFrames⟩
  let afterCacheCall : StructuredWasmState Host :=
    ⟨store, .running {locals with values := [physical]}
      (.call s.mark :: publishRest), branchFrames⟩
  let afterCacheReturn : StructuredWasmState Host :=
    ⟨afterCacheStore, .running {locals with values := [physical]} publishRest, branchFrames⟩
  let valueStore := writeWasmGlobal afterCacheStore valueIndex physical
  let afterValue : StructuredWasmState Host :=
    ⟨valueStore, .running {locals with values := []} (.const 1 :: .globalSet flagIndex :: []),
      branchFrames⟩
  let afterConst : StructuredWasmState Host :=
    ⟨valueStore, .running {locals with values := [.i32 1]} (.globalSet flagIndex :: []),
      branchFrames⟩
  let publishedStore := writeWasmGlobal valueStore flagIndex (.i32 1)
  let afterPublished : StructuredWasmState Host :=
    ⟨publishedStore, .running {locals with values := []} [], branchFrames⟩
  let afterLabel : StructuredWasmState Host :=
    ⟨publishedStore, .running {locals with values := []} readRest, frames⟩
  let afterRead : StructuredWasmState Host :=
    ⟨publishedStore, .running {locals with values := [physical]} (.ret :: rest), frames⟩
  have evaluatorReturnStep : returnMachine cache trap target.wasmModule hosts.env time
      ⟨store, .returning [physical],
        .call 1 [] locals s.publish :: branchFrames⟩ = .inr afterEvaluatorReturn := by
    simp [returnMachine, targetStepWithTerminal, afterEvaluatorReturn, branchFrames]
  have evaluatorReturnAt : atTime (returnMachine cache trap target.wasmModule hosts.env)
      start (time + 1) = .inr afterEvaluatorReturn := step_atTime reached evaluatorReturnStep
  have invoke : (cacheSetFn s.name s.kind).invoke store [physical] =
      .Return [physical] afterCacheStore := by
    simpa [cacheSetFn] using operation
  have cacheFacts := FirTalos.HostedSteps.return_step
    (isAtomic := hostedAtomic)
    (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
    (terminal := readReturn cache)
    (classify := classifyHeapTrap (viewEvents id) trap)
    (source := source) (spell := spell) (target := target) (hosts := hosts)
    (op := .cacheSet s.name s.kind) (id := s.mark) (hf := cacheSetFn s.name s.kind)
    (initial := store) (final := afterCacheStore) (args := [physical]) (results := [physical])
    adapted resolved called (by rfl) (by rfl) (by rfl) invoke locals [] publishRest branchFrames
  have cacheStep : returnMachine cache trap target.wasmModule hosts.env (time + 1)
      afterEvaluatorReturn = .inr afterCacheReturn := by
    have h := cacheFacts.2 (time + 1)
    simpa [returnMachine, afterEvaluatorReturn, afterCacheReturn, afterCacheCall,
      branchFrames, publishRest, Slot.publish] using h
  have afterCacheAt : atTime (returnMachine cache trap target.wasmModule hosts.env) start
      (time + 2) = .inr afterCacheReturn := step_atTime evaluatorReturnAt cacheStep
  have valueFound : afterCacheStore.globals.globals[valueIndex]? = some valueCellValue := by
    rw [cacheSetStep_preserves_globals operation]
    simpa [valueIndex] using valueCell
  have valueStep : returnMachine cache trap target.wasmModule hosts.env (time + 2)
      afterCacheReturn = .inr afterValue := by
    change targetStepWithTerminal hostedAtomic
      (fun st : Wasm.Store Host => st.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env (time + 2)
      afterCacheReturn = .inr afterValue
    simpa [afterCacheReturn, afterValue, valueStore, publishRest, valueIndex, flagIndex] using
      (cache_atomic_set (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        target.wasmModule hosts.env (index := valueIndex) (store := afterCacheStore)
        (locals := locals) (below := []) (rest := .const 1 :: .globalSet flagIndex :: [])
        (frames := branchFrames) (value := physical) (old := valueCellValue)
        (n := time + 2) rfl valueFound)
  have afterValueAt : atTime (returnMachine cache trap target.wasmModule hosts.env) start
      (time + 3) = .inr afterValue := step_atTime afterCacheAt valueStep
  have constStep : returnMachine cache trap target.wasmModule hosts.env (time + 3)
      afterValue = .inr afterConst := by
    change targetStepWithTerminal hostedAtomic
      (fun st : Wasm.Store Host => st.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env (time + 3)
      afterValue = .inr afterConst
    simpa [afterValue, afterConst] using
      (cache_atomic_const_one (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        target.wasmModule hosts.env (store := valueStore)
        (locals := {locals with values := []})
        (rest := .globalSet flagIndex :: []) (frames := branchFrames)
        (n := time + 3) rfl)
  have afterConstAt : atTime (returnMachine cache trap target.wasmModule hosts.env) start
      (time + 4) = .inr afterConst := step_atTime afterValueAt constStep
  have flagFound : valueStore.globals.globals[flagIndex]? = some flagCellValue := by
    change (writeWasmGlobal afterCacheStore valueIndex physical).globals.globals[flagIndex]? =
      some flagCellValue
    rw [writeWasmGlobal_get_ne (by simp [valueIndex, flagIndex])]
    rw [cacheSetStep_preserves_globals operation]
    simpa [flagIndex] using flagCell
  have flagStep' : returnMachine cache trap target.wasmModule hosts.env (time + 4)
      afterConst = .inr afterPublished := by
    change targetStepWithTerminal hostedAtomic
      (fun st : Wasm.Store Host => st.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env (time + 4)
      afterConst = .inr afterPublished
    simpa [afterConst, afterPublished, publishedStore, valueStore, flagIndex] using
      (cache_atomic_set (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        target.wasmModule hosts.env (index := flagIndex) (store := valueStore)
        (locals := locals) (below := []) (rest := []) (frames := branchFrames)
        (value := .i32 1) (old := flagCellValue) (n := time + 4) rfl flagFound)
  have afterPublishedAt : atTime (returnMachine cache trap target.wasmModule hosts.env) start
      (time + 5) = .inr afterPublished := step_atTime afterConstAt flagStep'
  have labelStep : returnMachine cache trap target.wasmModule hosts.env (time + 5)
      afterPublished = .inr afterLabel := by
    simp [returnMachine, targetStepWithTerminal, afterPublished, afterLabel,
      branchFrames, readRest, Slot.read]
  have afterLabelAt : atTime (returnMachine cache trap target.wasmModule hosts.env) start
      (time + 6) = .inr afterLabel := step_atTime afterPublishedAt labelStep
  have publishedValue : publishedStore.globals.globals[valueIndex]? = some physical := by
    change (writeWasmGlobal valueStore flagIndex (.i32 1)).globals.globals[valueIndex]? =
      some physical
    rw [writeWasmGlobal_get_ne (by simp [valueIndex, flagIndex])]
    change (writeWasmGlobal afterCacheStore valueIndex physical).globals.globals[valueIndex]? =
      some physical
    exact writeWasmGlobal_get_self valueFound
  have getStep : returnMachine cache trap target.wasmModule hosts.env (time + 6)
      afterLabel = .inr afterRead := by
    change targetStepWithTerminal hostedAtomic
      (fun st : Wasm.Store Host => st.host.runtime.trace) (readReturn cache)
      (classifyHeapTrap (viewEvents id) trap) target.wasmModule hosts.env (time + 6)
      afterLabel = .inr afterRead
    simpa [afterLabel, afterRead, readRest, Slot.read] using
      (cache_atomic_get (isAtomic := hostedAtomic)
        (trace := fun st : Wasm.Store Host => st.host.runtime.trace)
        (terminal := readReturn cache)
        (classify := classifyHeapTrap (viewEvents id) trap)
        target.wasmModule hosts.env (index := valueIndex) (store := publishedStore)
        (locals := {locals with values := []}) (rest := .ret :: rest) (frames := frames)
        (value := physical) (n := time + 6) rfl publishedValue)
  have afterReadAt : atTime (returnMachine cache trap target.wasmModule hosts.env) start
      (time + 7) = .inr afterRead := step_atTime afterLabelAt getStep
  have retStep : returnMachine cache trap target.wasmModule hosts.env (time + 7)
      afterRead = .inr ⟨publishedStore, .returning [physical], frames⟩ := by
    simp [returnMachine, targetStepWithTerminal, afterRead]
  have finalAt : atTime (returnMachine cache trap target.wasmModule hosts.env) start
      (time + 8) = .inr ⟨publishedStore, .returning [physical], frames⟩ :=
    step_atTime afterReadAt retStep
  simpa [publishedStore, valueStore, valueIndex, flagIndex, Nat.add_assoc] using finalAt

end FirTalos.ExportRoutingRefinement
