import FirBlueprint.Targets.PapPhysicalCapture
import FirBlueprint.Targets.PapCheckRelocation

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Contracts FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

open PairProgram PairProgram.Invocation

private theorem pap_run_counts_aux
    (q : Invocation)
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {provider : ConcreteExternalImpl} {w : RefinementWitness} {addr : Word32}
    (hInc : ∀ (st : Wasm.Store Host) (n amt idx : Nat),
      0 < n →
      n + amt < UInt32.size →
      FirTalos.callIndex? (pairModule q) (.runtime (.inc amt true)) = some idx →
      ExecutionState provider (q.liveHeap n) st w 0 →
      ∃ next,
        (∀ f, Wasm.run f m idx st [.i32 (UInt32.ofNat addr.value)] env = .Success [] next) ∧
        ExecutionState provider (q.liveHeap (n + amt)) next w 0 ∧
        next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
        next.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject =
          st.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject)
    (hDec : ∀ (st : Wasm.Store Host) (n amt idx : Nat),
      amt < n →
      n < UInt32.size →
      FirTalos.callIndex? (pairModule q) (.runtime (.dec amt true none)) = some idx →
      ExecutionState provider (q.liveHeap n) st w 0 →
      ∃ next,
        (∀ f, Wasm.run f m idx st [.i32 (UInt32.ofNat addr.value)] env = .Success [] next) ∧
        ExecutionState provider (q.liveHeap (n - amt)) next w 0 ∧
        next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
        next.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject =
          st.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject)
    {steps : List (Bool × Nat)} {ids : List Nat}
    (hPaired : List.Forall₂
      (fun step id =>
        FirTalos.callIndex? (pairModule q)
          (.runtime (if step.1 then .inc step.2 true else .dec step.2 true none)) = some id)
      steps ids)
    {n final : Nat} {st : Wasm.Store Host}
    (hPos : 0 < n) (hFits : n < UInt32.size)
    (hBal : rcBalance n steps = some final)
    (hState : ExecutionState provider (q.liveHeap n) st w 0) :
    ∃ counted,
      ExecutionState provider (q.liveHeap final) counted w 0 ∧
      counted.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
      counted.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject =
        st.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject ∧
      ∀ f, CountRuns m env (.i32 (UInt32.ofNat addr.value)) f ids st counted := by
  induction hPaired generalizing n st with
  | nil =>
    cases Option.some.inj hBal
    exact ⟨st, hState, rfl, rfl, fun _ => CountRuns.nil st⟩
  | @cons step idx rest restIds hHead _ ih =>
    rcases step with ⟨isInc, amt⟩
    cases isInc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hHead
      rw [rcBalance] at hBal
      by_cases hLt : amt < n
      · simp only [hLt, ↓reduceIte] at hBal
        obtain ⟨mid, hRun, hMidState, hMidCursor, hMidField⟩ := hDec st n amt idx hLt hFits hHead hState
        obtain ⟨counted, hFinalState, hFinalCursor, hFinalField, hTailRuns⟩ :=
          ih (by omega) (by omega) hBal hMidState
        exact ⟨counted, hFinalState, hFinalCursor.trans hMidCursor,
          hFinalField.trans hMidField,
          fun f => CountRuns.cons (hRun f) (hTailRuns f)⟩
      · simp only [hLt, ↓reduceIte] at hBal
        cases hBal
    | true =>
      simp only [↓reduceIte] at hHead
      rw [rcBalance] at hBal
      by_cases hSumFits : n + amt < UInt32.size
      · simp only [hSumFits, ↓reduceIte] at hBal
        obtain ⟨mid, hRun, hMidState, hMidCursor, hMidField⟩ := hInc st n amt idx hPos hSumFits hHead hState
        obtain ⟨counted, hFinalState, hFinalCursor, hFinalField, hTailRuns⟩ :=
          ih (by omega) hSumFits hBal hMidState
        exact ⟨counted, hFinalState, hFinalCursor.trans hMidCursor,
          hFinalField.trans hMidField,
          fun f => CountRuns.cons (hRun f) (hTailRuns f)⟩
      · simp only [hSumFits, ↓reduceIte] at hBal
        cases hBal

/-- Executing the relocated reference-count tape `i.counts` along a balanced
schedule `q.steps` from `ExecutionState provider (q.liveHeap 1) live w 0`
reaches a store `counted` with `ExecutionState provider (q.liveHeap q.owners) counted w 0`,
unchanged cursor and capture lane, and `CountRuns` at every fuel, assuming only the
single-step increment and decrement laws for `m` and `env`. -/
theorem pap_run_counts
    (q : Invocation) (i : ScheduleIndices q)
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {provider : ConcreteExternalImpl} {w : RefinementWitness} {addr : Word32}
    {live : Wasm.Store Host}
    (state : ExecutionState provider (q.liveHeap 1) live w 0)
    (hInc : ∀ (st : Wasm.Store Host) (n amt idx : Nat),
      0 < n →
      n + amt < UInt32.size →
      FirTalos.callIndex? (pairModule q) (.runtime (.inc amt true)) = some idx →
      ExecutionState provider (q.liveHeap n) st w 0 →
      ∃ next,
        (∀ f, Wasm.run f m idx st [.i32 (UInt32.ofNat addr.value)] env = .Success [] next) ∧
        ExecutionState provider (q.liveHeap (n + amt)) next w 0 ∧
        next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
        next.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject =
          st.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject)
    (hDec : ∀ (st : Wasm.Store Host) (n amt idx : Nat),
      amt < n →
      n < UInt32.size →
      FirTalos.callIndex? (pairModule q) (.runtime (.dec amt true none)) = some idx →
      ExecutionState provider (q.liveHeap n) st w 0 →
      ∃ next,
        (∀ f, Wasm.run f m idx st [.i32 (UInt32.ofNat addr.value)] env = .Success [] next) ∧
        ExecutionState provider (q.liveHeap (n - amt)) next w 0 ∧
        next.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
        next.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject =
          st.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject) :
    ∃ counted,
      ExecutionState provider (q.liveHeap q.owners) counted w 0 ∧
      counted.host.runtime.heap.heapCursor = live.host.runtime.heap.heapCursor ∧
      counted.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject =
        live.host.runtime.heap.memory.readClosureCapture (closureCaptureAddress addr.value 0) .tobject ∧
      ∀ f, CountRuns m env (.i32 (UInt32.ofNat addr.value)) f i.counts live counted :=
  pap_run_counts_aux q hInc hDec (retained_counts q i) Nat.zero_lt_one (by decide) q.balanced state

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
