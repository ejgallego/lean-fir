import FirTalos.HostedDirect

namespace FirTalos.HostedSteps

open Lean Lean.Compiler Fir.LeanIR Fir.Compiler Fir.Compiler.Contract Fir.Compiler.Simulation
open Fir.Wasm Fir.Wasm.Concrete Fir.Wasm.Concrete.SpecHeap
open FirTalos.Concrete FirTalos.Correctness FirTalos.GenericTargetMachine FirTalos.Simulation
open FirTalos.HostedTrace

private theorem classifyHeapTrap_ne_terminates
    {trap : Nat → Wasm.Store Host → HostedOutcome}
    (failure : ∀ n s tr world r, trap n s ≠ .terminates tr world r)
    (n : Nat) (store : Wasm.Store Host) (tr : Array ConcreteExternalEvent)
    (world : Nat) (r : RawTargetResult) :
    classifyHeapTrap (viewEvents id) trap n store ≠ .terminates tr world r := by
  intro classified
  cases hf : store.host.failure? with
  | none => exact failure n store tr world r (by simpa [classifyHeapTrap, hf] using classified)
  | some hostFailure =>
    cases hostFailure with
    | runtime concreteTrap =>
      cases concreteTrap with
      | source sourceFailure =>
        exact failure n store tr world r (by simpa [classifyHeapTrap, hf] using classified)
      | target targetFailure =>
        cases targetFailure with
        | global globalFailure =>
          exact failure n store tr world r (by simpa [classifyHeapTrap, hf] using classified)
        | memory memoryFailure =>
          cases memoryFailure
          case addressSpaceExhausted requestedEnd =>
            simp only [classifyHeapTrap, hf] at classified
            by_cases shortage : wordModulus - store.host.runtime.heap.heapCursor <
                requestedEnd - store.host.runtime.heap.heapCursor
            · simp [shortage] at classified
            · exact failure n store tr world r (by simpa [shortage] using classified)
          all_goals
            exact failure n store tr world r (by simpa [classifyHeapTrap, hf] using classified)
    | arityMismatch expected actual =>
      exact failure n store tr world r (by simpa [classifyHeapTrap, hf] using classified)
    | laneMismatch index expected =>
      exact failure n store tr world r (by simpa [classifyHeapTrap, hf] using classified)
    | resultLaneMismatch expected actual =>
      exact failure n store tr world r (by simpa [classifyHeapTrap, hf] using classified)
    | unsupportedScalarKind kind =>
      exact failure n store tr world r (by simpa [classifyHeapTrap, hf] using classified)

private theorem readReturn_caches
    {cache : CacheProjection} {store : Wasm.Store Host}
    {values : List Wasm.Value} {tr : Array ConcreteExternalEvent}
    {world : Nat} {r : RawTargetResult}
    (read : readReturn cache store values = .terminates tr world r) :
    r.final.caches = cache store := by
  cases values with
  | nil => simp [readReturn] at read
  | cons value tail =>
    cases tail with
    | cons next rest => simp [readReturn] at read
    | nil =>
      cases lane : returnedLane value with
      | none => simp [readReturn, lane] at read
      | some result =>
        simp only [readReturn, lane] at read
        cases read
        rfl

private theorem step_terminates_caches
    {cache : CacheProjection} {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {stepIdx : Nat} {state : StructuredWasmState Host}
    {tr : Array ConcreteExternalEvent} {world : Nat} {r : RawTargetResult}
    (failure : ∀ n s tr world r, trap n s ≠ .terminates tr world r)
    (stepped : returnMachine cache trap wm env stepIdx state =
      .inl (.terminates tr world r)) :
    ∃ store, r.final.caches = cache store := by
  have noTrap : ∀ n store,
      classifyHeapTrap (viewEvents id) trap n store ≠ .terminates tr world r :=
    fun n store => classifyHeapTrap_ne_terminates failure n store tr world r
  unfold returnMachine at stepped
  unfold targetStepWithTerminal at stepped
  split at stepped
  · exact ⟨state.store,
      readReturn_caches (Sum.inl.inj (β := StructuredWasmState Host)
        (by simpa using stepped))⟩
  all_goals repeat' (first | split at stepped | simp_all)

theorem returnMachine_slotted
    {cache : CacheProjection}
    {trap : Nat → Wasm.Store Host → HostedOutcome}
    {wm : Wasm.Module} {env : Wasm.HostEnv Host}
    {start : StructuredWasmState Host}
    {t : Array ConcreteExternalEvent} {w : Nat} {r : RawTargetResult}
    {slots : List Lean.Name}
    (read : ∀ s, ∀ c ∈ cache s, c.1 ∈ slots)
    (failure : ∀ n s tr world r, trap n s ≠ .terminates tr world r)
    (run : TraceRuns (returnMachine cache trap wm env) hostedTrace hostedWorld start
      (.terminates t w r)) :
    ∀ c ∈ r.final.caches, c.1 ∈ slots := by
  cases run with
  | finite =>
    rename_i steps stopped
    induction steps with
    | zero => simp [atTime_zero] at stopped
    | succ steps ih =>
      rw [atTime_succ] at stopped
      cases reached : atTime (returnMachine cache trap wm env) start steps with
      | inl behavior =>
        have priorStop : atTime (returnMachine cache trap wm env) start steps =
            .inl (.terminates t w r) := by simpa [reached] using stopped
        exact ih priorStop
      | inr state =>
        have stepStop : returnMachine cache trap wm env steps state =
            .inl (.terminates t w r) := by simpa [reached] using stopped
        obtain ⟨store, caches⟩ := step_terminates_caches failure stepStop
        rw [caches]
        exact read store
  | infinite =>
    rename_i path outcome
    cases outcome

end FirTalos.HostedSteps
