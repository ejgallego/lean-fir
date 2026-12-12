import FirBlueprint.Targets.CapturedAffineSuccess
import FirBlueprint.Targets.CapturedLengthSpine

/-! Repeat the captured affine export in one live store. Every call consumes
the physical answer of the previous call as its left input; the right input
is retained unchanged. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.NatFragment
open FirBlueprint.Targets.CapturedRealAlgorithms.Affine
open FirBlueprint.Targets.CapturedRealAlgorithms.NaturalHost
open FirBlueprint.Targets.UnifiedFragment.Captures
open private RuntimeExtension RuntimeExtension.refl RuntimeExtension.trans
  RuntimeExtension.natural TemporaryNat.argument CellsBefore
  from FirBlueprint.Targets.CapturedRealAlgorithms
open private Compiles from FirBlueprint.Targets.UnifiedArrayExtension

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

/-- The source result for one affine export invocation. -/
def affineStepValue (a b : Nat) : Nat := (a + b) + (a + 1)

/-- The value after `count` repeated affine invocations. -/
def iterateValue (b a : Nat) : Nat → Nat
  | 0 => a
  | n + 1 => iterateValue b (affineStepValue a b) n

/-- Concrete allocations charged by `count` consecutive affine invocations. -/
def iterateCost (b a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => affineBytes a b + iterateCost b (affineStepValue a b) n

@[simp] theorem iterateValue_shift (b a n : Nat) :
    iterateValue b a (n + 1) = iterateValue b (affineStepValue a b) n := rfl

theorem iterateValue_step (b : Nat) : ∀ n a,
    iterateValue b (affineStepValue a b) n = affineStepValue (iterateValue b a n) b := by
  intro n
  induction n with
  | zero => intro a; rfl
  | succ n ih =>
    intro a
    change iterateValue b (affineStepValue (affineStepValue a b) b) n =
      affineStepValue (iterateValue b (affineStepValue a b) n) b
    exact ih (affineStepValue a b)

theorem iterateValue_recurrence (b a n : Nat) :
    iterateValue b a (n + 1) = affineStepValue (iterateValue b a n) b := by
  rw [iterateValue_shift]
  exact iterateValue_step b n a

theorem iterateValue_closedForm (b a : Nat) : ∀ n : Nat,
    iterateValue b a n = 2 ^ n * a + (2 ^ n - 1) * (b + 1) := by
  intro n
  induction n with
  | zero => simp [iterateValue]
  | succ n ih =>
    rw [iterateValue_recurrence, ih]
    have powStep : 2 ^ (n + 1) = 2 ^ n * 2 := by rw [Nat.pow_succ]
    have powMinus : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by
      rw [powStep]
      have positive : 1 ≤ 2 ^ n := by
        have nonzero : 0 < 2 ^ n := Nat.pow_pos (by decide)
        omega
      have minusAdd : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel positive
      omega
    rw [powMinus, powStep]
    simp only [affineStepValue]
    ring

theorem iterateCost_recurrence (b a : Nat) : ∀ n : Nat,
    iterateCost b a (n + 1) =
      iterateCost b a n + affineBytes (iterateValue b a n) b := by
  intro n
  induction n generalizing a with
  | zero => simp [iterateCost, iterateValue]
  | succ n ih =>
    have step := ih (affineStepValue a b)
    calc
      iterateCost b a (n + 1 + 1) =
          affineBytes a b + iterateCost b (affineStepValue a b) (n + 1) := rfl
      _ = affineBytes a b +
          (iterateCost b (affineStepValue a b) n +
            affineBytes (iterateValue b (affineStepValue a b) n) b) := by rw [step]
      _ = iterateCost b a (n + 1) + affineBytes (iterateValue b a (n + 1)) b := by
        simp only [iterateCost, iterateValue_shift, Nat.add_assoc]

/-- If the complete request is too large, some finite prefix fits and the
next invocation is the first one whose full addition plan does not. -/
theorem firstUnfitIteration (b a cursor count : Nat)
    (valid : cursor ≤ wordModulus)
    (short : wordModulus < cursor + iterateCost b a count) :
    ∃ k, k < count ∧ cursor + iterateCost b a k ≤ wordModulus ∧
      wordModulus < cursor + iterateCost b a k +
        affineBytes (iterateValue b a k) b := by
  induction count with
  | zero => simp [iterateCost] at short; omega
  | succ count ih =>
    by_cases fits : cursor + iterateCost b a count ≤ wordModulus
    · refine ⟨count, by omega, fits, ?_⟩
      have short' := short
      rw [iterateCost_recurrence b a count] at short'
      simpa only [← Nat.add_assoc] using short'
    · have previousShort : wordModulus < cursor + iterateCost b a count :=
        Nat.lt_of_not_ge fits
      obtain ⟨k, bound, paid, failed⟩ := ih previousShort
      exact ⟨k, by omega, paid, failed⟩

/-- Run the affine export repeatedly, passing the returned physical value
directly into the next call and keeping the physical right operand fixed. -/
def repeatAffine (m : Wasm.Module) (env : Wasm.HostEnv Host) :
    Nat → Wasm.Store Host → Wasm.Value → Wasm.Value → Wasm.Result Host
  | 0, st, _right, left => .Success [left] st
  | n + 1, st, right, left =>
    match Wasm.run 1 m 3 st [right, left] env with
    | .Success [answer] after => repeatAffine m env n after right answer
    | outcome => outcome

/-- The successful physical calls made by `repeatAffine`. -/
inductive PhysicalIterate (m : Wasm.Module) (env : Wasm.HostEnv Host) :
    Nat → Wasm.Store Host → Wasm.Value → Wasm.Value → Wasm.Store Host → Wasm.Value → Prop where
  | zero {st right left} :
      PhysicalIterate m env 0 st right left st left
  | cons {n st mid final right left answer result} :
      Wasm.run 1 m 3 st [right, left] env = .Success [answer] mid →
      PhysicalIterate m env n mid right answer final result →
      PhysicalIterate m env (n + 1) st right left final result

theorem repeatAffine_of_physicalIterate {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {n : Nat} {st final : Wasm.Store Host} {right left result : Wasm.Value}
    (run : PhysicalIterate m env n st right left final result) :
    repeatAffine m env n st right left = .Success [result] final := by
  induction run with
  | zero => rfl
  | @cons n st mid final right left answer result head tail ih =>
    simp [repeatAffine, head, ih]

def IterationOutcome (m : Wasm.Module) (env : Wasm.HostEnv Host)
    (rt : RuntimeState) (w : RefinementWitness) (st : Wasm.Store Host)
    (left right : Word32) (y : Value) (a b : Nat) (count : Nat) : Prop :=
  ∃ finalRt finalW finalState answer result,
    PhysicalIterate m env count st
      (physicalOfLane (.word32 right)) (physicalOfLane (.word32 left))
      finalState (physicalOfLane (.word32 answer)) ∧
    w.Extends finalW ∧ Ready finalRt finalW finalState ∧
    RuntimeExtension rt finalRt ∧
    NatArgument finalRt result (iterateValue b a count) ∧
    ValueRel finalW .tobject (.word32 answer) result ∧
    NatArgument finalRt y b ∧
    ValueRel finalW .tobject (.word32 right) y ∧
    finalState.host.runtime.heap.heapCursor =
      st.host.runtime.heap.heapCursor + iterateCost b a count ∧
    finalState.host.runtime.trace.size = st.host.runtime.trace.size + 3 * count ∧
    repeatAffine m env count st (physicalOfLane (.word32 right))
      (physicalOfLane (.word32 left)) =
        .Success [physicalOfLane (.word32 answer)] finalState ∧
    decodeResult? finalState [physicalOfLane (.word32 answer)] =
      some (iterateValue b a count)

theorem successful_iterations :
    ∀ (count : Nat) {m : Wasm.Module} {env : Wasm.HostEnv Host}
      {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
      {x y : Value} {a b : Nat} {left right : Word32},
      AffineMachine.Layout m env → Ready rt w st →
      NatArgument rt x a → NatArgument rt y b →
      ValueRel w .tobject (.word32 left) x →
      ValueRel w .tobject (.word32 right) y →
      st.host.runtime.heap.heapCursor + iterateCost b a count ≤ wordModulus →
      IterationOutcome m env rt w st left right y a b count := by
  intro count
  induction count with
  | zero =>
    intro m env rt w st x y a b left right layout ready leftArg rightArg leftRel rightRel room
    have post : RefinedReturnPost rt x .tobject [] st
        [physicalOfLane (.word32 left)] := by
      refine ⟨w, physicalOfLane (.word32 left), ready.related, ready.clean, ?_, rfl⟩
      exact .word32 leftRel
    refine ⟨rt, w, st, left, x, .zero, ?_, ready, ?_, leftArg, leftRel,
      rightArg, rightRel, ?_, ?_, ?_, decodedResult leftArg post⟩
    · exact RefinementWitness.Extends.refl w
    · exact RuntimeExtension.refl rt
    · simp [iterateCost]
    · simp
    · rfl
  | succ count ih =>
    intro m env rt w st x y a b left right layout ready leftArg rightArg leftRel rightRel room
    have oneRoom : st.host.runtime.heap.heapCursor + affineBytes a b ≤ wordModulus := by
      simp [iterateCost] at room
      omega
    rcases successful_execution layout ready leftArg rightArg leftRel rightRel oneRoom with
      ⟨rt₁, w₁, st₁, answer₁, value₁, firstRun, extW₁, ready₁, extRt₁,
        temp₁, rel₁, cursor₁, trace₁, decoded₁⟩
    have rightArg₁ := RuntimeExtension.natural extRt₁
      ready.related.heap.locationsBeforeNext rightArg
    have rightRel₁ := rightRel.witnessExtension extW₁
    have tailRoom : st₁.host.runtime.heap.heapCursor +
        iterateCost b (affineStepValue a b) count ≤ wordModulus := by
      rw [cursor₁]
      simp [iterateCost] at room
      omega
    rcases ih layout ready₁ (TemporaryNat.argument temp₁) rightArg₁ rel₁ rightRel₁ tailRoom with
      ⟨rt₂, w₂, st₂, answer₂, value₂, restRuns, extW₂, ready₂, extRt₂,
        temp₂, rel₂, rightArg₂, rightRel₂, cursor₂, trace₂, repeated, decoded₂⟩
    have sequence : PhysicalIterate m env (count + 1) st
        (physicalOfLane (.word32 right)) (physicalOfLane (.word32 left))
        st₂ (physicalOfLane (.word32 answer₂)) := by
      exact .cons firstRun restRuns
    have repeatedFromStart := repeatAffine_of_physicalIterate sequence
    refine ⟨rt₂, w₂, st₂, answer₂, value₂, sequence, extW₁.trans extW₂,
      ready₂, RuntimeExtension.trans extRt₁ extRt₂, ?_, rel₂, rightArg₂, rightRel₂,
      ?_, ?_, repeatedFromStart, decoded₂⟩
    · simpa [affineStepValue] using temp₂
    · calc
        st₂.host.runtime.heap.heapCursor =
            st₁.host.runtime.heap.heapCursor + iterateCost b (affineStepValue a b) count := cursor₂
        _ = (st.host.runtime.heap.heapCursor + affineBytes a b) +
            iterateCost b (affineStepValue a b) count := by rw [cursor₁]
        _ = st.host.runtime.heap.heapCursor + iterateCost b a (count + 1) := by
          simp [iterateCost, Nat.add_assoc]
    · calc
        st₂.host.runtime.trace.size = st₁.host.runtime.trace.size + 3 * count := trace₂
        _ = (st.host.runtime.trace.size + 3) + 3 * count := by rw [trace₁]
        _ = st.host.runtime.trace.size + 3 * (count + 1) := by omega

/-- If the next invocation cannot pay for all three additions, expose the
first actual failing host call and its exact allocation request. -/
theorem failed_invocation {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
    {x y : Value} {a b : Nat} {left right : Word32}
    (layout : AffineMachine.Layout m env) (ready : Ready rt w st)
    (leftArg : NatArgument rt x a) (rightArg : NatArgument rt y b)
    (leftRel : ValueRel w .tobject (.word32 left) x)
    (rightRel : ValueRel w .tobject (.word32 right) y)
    (short : wordModulus < st.host.runtime.heap.heapCursor + affineBytes a b) :
    ∃ last msg, Prefix st left right last msg ∧
      FailedAt st.host.runtime.heap.heapCursor a b last st.host.runtime.trace.size ∧
      Wasm.run 1 m 3 st
        [physicalOfLane (.word32 right), physicalOfLane (.word32 left)] env = .Trap last msg := by
  obtain ⟨last, msg, calls, failed⟩ :=
    prefix_of_short ready leftArg rightArg leftRel rightRel short
  refine ⟨last, msg, calls, failed, ?_⟩
  cases calls with
  | first fault =>
    exact AffineMachine.trapAtFirstAddition layout fault
  | @second mid sum first lit fault =>
    exact AffineMachine.trapAtSecondAddition layout first lit fault
  | @third mid sum next plusOne first lit second fault =>
    exact AffineMachine.trapAtThirdAddition layout first lit second fault

/-- A finite sequence with `n` successful invocations followed by the
first trapped invocation. -/
inductive PhysicalFailAfter (m : Wasm.Module) (env : Wasm.HostEnv Host) :
    Nat → Wasm.Store Host → Wasm.Value → Wasm.Value → Wasm.Store Host → String → Prop where
  | fail {st right left terminal msg} :
      Wasm.run 1 m 3 st [right, left] env = .Trap terminal msg →
      PhysicalFailAfter m env 0 st right left terminal msg
  | cons {n st mid terminal right left answer msg} :
      Wasm.run 1 m 3 st [right, left] env = .Success [answer] mid →
      PhysicalFailAfter m env n mid right answer terminal msg →
      PhysicalFailAfter m env (n + 1) st right left terminal msg

private theorem PhysicalIterate.failAfter {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {n : Nat} {st mid terminal : Wasm.Store Host} {right left current : Wasm.Value}
    {msg : String}
    (calls : PhysicalIterate m env n st right left mid current)
    (fault : Wasm.run 1 m 3 mid [right, current] env = .Trap terminal msg) :
    PhysicalFailAfter m env n st right left terminal msg := by
  induction calls with
  | zero => exact .fail fault
  | @cons n st after mid right left answer current head tail ih =>
    exact .cons head (ih fault)

theorem repeatAffine_of_failedPrefix {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {n : Nat} {st terminal : Wasm.Store Host} {right left : Wasm.Value} {msg : String}
    (failed : PhysicalFailAfter m env n st right left terminal msg) :
    repeatAffine m env (n + 1) st right left = .Trap terminal msg := by
  induction failed with
  | fail fault => simp [repeatAffine, fault]
  | @cons n st mid terminal right left answer msg head tail ih =>
    rw [repeatAffine, head]
    exact ih

private theorem repeatAffine_of_failedPrefix_for_more {m : Wasm.Module}
    {env : Wasm.HostEnv Host} {n : Nat} {st terminal : Wasm.Store Host}
    {right left : Wasm.Value} {msg : String}
    (failed : PhysicalFailAfter m env n st right left terminal msg) (extra : Nat) :
    repeatAffine m env (extra + n + 1) st right left = .Trap terminal msg := by
  induction failed with
  | fail fault => simp [repeatAffine, fault]
  | @cons n st mid terminal right left answer msg head tail ih =>
    rw [repeatAffine, head]
    exact ih

/-- The physical runner stops at the first failing call after the stated
successful prefix. -/
theorem repeatAffine_firstFailure {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {n : Nat} {st mid terminal : Wasm.Store Host} {right left current : Wasm.Value}
    {msg : String}
    (calls : PhysicalIterate m env n st right left mid current)
    (fault : Wasm.run 1 m 3 mid [right, current] env = .Trap terminal msg) :
    repeatAffine m env (n + 1) st right left = .Trap terminal msg := by
  exact repeatAffine_of_failedPrefix (PhysicalIterate.failAfter calls fault)

/-- After a verified successful prefix, lack of space makes the next
invocation's exact first failed import observable in the compiled runner. -/
theorem firstFailure_after_successful_iterations
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
    {x y : Value} {a b : Nat} {left right : Word32} {count : Nat}
    (layout : AffineMachine.Layout m env) (ready : Ready rt w st)
    (leftArg : NatArgument rt x a) (rightArg : NatArgument rt y b)
    (leftRel : ValueRel w .tobject (.word32 left) x)
    (rightRel : ValueRel w .tobject (.word32 right) y)
    (room : st.host.runtime.heap.heapCursor + iterateCost b a count ≤ wordModulus)
    (short : wordModulus < st.host.runtime.heap.heapCursor + iterateCost b a count +
      affineBytes (iterateValue b a count) b) :
    ∃ last msg,
      FailedAt (st.host.runtime.heap.heapCursor + iterateCost b a count)
        (iterateValue b a count) b last
        (st.host.runtime.trace.size + 3 * count) ∧
      repeatAffine m env (count + 1) st
        (physicalOfLane (.word32 right)) (physicalOfLane (.word32 left)) =
        .Trap last msg := by
  obtain ⟨finalRt, finalW, finalState, answer, value, calls,
      _, finalReady, _, natural, repr, rightNatural, rightRepr,
      cursor, events, _, _⟩ := successful_iterations count layout ready leftArg rightArg
        leftRel rightRel room
  have fails := failed_invocation layout finalReady natural rightNatural repr rightRepr (by
    rw [cursor]
    exact short)
  obtain ⟨last, msg, _, failedAt, fault⟩ := fails
  have stopped := repeatAffine_firstFailure calls fault
  refine ⟨last, msg, ?_, stopped⟩
  rw [← cursor, ← events]
  exact failedAt

theorem firstFailure_after_successful_iterations_for_more
    {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
    {x y : Value} {a b : Nat} {left right : Word32} {count requested : Nat}
    (layout : AffineMachine.Layout m env) (ready : Ready rt w st)
    (leftArg : NatArgument rt x a) (rightArg : NatArgument rt y b)
    (leftRel : ValueRel w .tobject (.word32 left) x)
    (rightRel : ValueRel w .tobject (.word32 right) y)
    (room : st.host.runtime.heap.heapCursor + iterateCost b a count ≤ wordModulus)
    (short : wordModulus < st.host.runtime.heap.heapCursor + iterateCost b a count +
      affineBytes (iterateValue b a count) b)
    (covers : count + 1 ≤ requested) :
    ∃ last msg,
      FailedAt (st.host.runtime.heap.heapCursor + iterateCost b a count)
        (iterateValue b a count) b last
        (st.host.runtime.trace.size + 3 * count) ∧
      repeatAffine m env requested st
        (physicalOfLane (.word32 right)) (physicalOfLane (.word32 left)) =
        .Trap last msg := by
  obtain ⟨finalRt, finalW, finalState, answer, value, calls,
      _, finalReady, _, natural, repr, rightNatural, rightRepr,
      cursor, events, _, _⟩ := successful_iterations count layout ready leftArg rightArg
        leftRel rightRel room
  have fails := failed_invocation layout finalReady natural rightNatural repr rightRepr (by
    rw [cursor]
    exact short)
  obtain ⟨last, msg, _, failedAt, fault⟩ := fails
  have failedCalls := PhysicalIterate.failAfter calls fault
  let extra := requested - (count + 1)
  have requestedEq : requested = extra + count + 1 := by
    dsimp [extra]
    omega
  have stopped := repeatAffine_of_failedPrefix_for_more failedCalls extra
  refine ⟨last, msg, ?_, ?_⟩
  · rw [← cursor, ← events]
    exact failedAt
  · rw [requestedEq]
    exact stopped

/-- Initial argument bytes plus the charge of a repeated execution. -/
def iterateInputBytes (a b count : Nat) : Nat :=
  naturalAllocationBytes a + naturalAllocationBytes b + iterateCost b a count

/-- Compile-time artifacts and the checked host environment determine this
closed runner. Input allocation happens once; repeated calls reuse the same
right physical word and feed each answer directly into the next call. -/
def evaluateIterations? (sym : Fir.Wasm.Module) (target : FirTalos.AdaptedModule)
    (hosts : ResolvedHosts) (count a b : Nat) : Option Nat := do
  let start := initialStore sym target.wasmModule unifiedProvider
  let (middle, left) ← (allocateNatural start.host.runtime.heap a).toOption
  let (heap, right) ← (allocateNatural middle b).toOption
  match repeatAffine target.wasmModule hosts.env count (replaceHeap start heap)
      (physicalOfLane (.word32 right)) (physicalOfLane (.word32 left)) with
  | .Success values final => decodeResult? final values
  | _ => none

theorem evaluateIterations_success {sym : Fir.Wasm.Module}
    {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {count a b : Nat}
    (compiled : Compiles capturedAffineNat sym target hosts)
    (room : heapBase + iterateInputBytes a b count ≤ wordModulus) :
    evaluateIterations? sym target hosts count a b = some (iterateValue b a count) := by
  obtain ⟨mid, heap, left, right, witness, first, second, cursor,
      leftRel, rightRel, state, leftArg, rightArg⟩ :=
    marshalPair sym target.wasmModule a b (iterateCost b a count) (by
      simpa [iterateInputBytes, Nat.add_assoc] using room)
  have ready : Ready (pairRuntime a b) witness (replaceHeap
      (initialStore sym target.wasmModule unifiedProvider) heap) := by
    refine ⟨state.related, state.clear, state.installed, state.tables.descriptors, ?_⟩
    exact ⟨state.budget.cursorPositive, by
      have enough := state.budget.endWithinAddressSpace
      omega⟩
  have remaining : heap.heapCursor + iterateCost b a count ≤ wordModulus := by
    rw [cursor]
    simpa [iterateInputBytes, Nat.add_assoc] using room
  obtain ⟨finalRt, finalW, finalState, answer, value, _, _, _, _, _, _, _, _,
      _, _, repeated, decoded⟩ :=
    successful_iterations count (AffineMachine.capturedAffineLayout compiled) ready
      leftArg rightArg leftRel rightRel remaining
  simp only [evaluateIterations?, first, Except.toOption, Bind.bind,
    Option.bind_some, second, repeated]
  exact decoded

/-- There is a compiled executable repeated runner for all natural inputs
whose initial representation and requested successful prefix fit. -/
theorem repeatExecutable :
    ∃ sym target hosts, Compiles capturedAffineNat sym target hosts ∧
      ∀ count a b, heapBase + iterateInputBytes a b count ≤ wordModulus →
        evaluateIterations? sym target hosts count a b = some (iterateValue b a count) := by
  obtain ⟨sym, target, hosts, compiled, _⟩ := affineExport
  exact ⟨sym, target, hosts, compiled, fun count a b room =>
    evaluateIterations_success compiled room⟩

/-- At the exact first unaffordable repeated invocation, the top-level
runner returns that trap's precise allocator failure after all earlier calls
have succeeded. -/
theorem repeatExecutable_firstFailure {sym : Fir.Wasm.Module}
    {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {count a b : Nat}
    (compiled : Compiles capturedAffineNat sym target hosts)
    (room : heapBase + iterateInputBytes a b count ≤ wordModulus)
    (short : wordModulus < heapBase + iterateInputBytes a b count +
      affineBytes (iterateValue b a count) b) :
    ∃ last,
      FailedAt (heapBase + naturalAllocationBytes a + naturalAllocationBytes b +
        iterateCost b a count) (iterateValue b a count) b last
        ((clearFailure (initialStore sym target.wasmModule unifiedProvider)).host.runtime.trace.size +
          3 * count) ∧
      evaluateIterations? sym target hosts (count + 1) a b = none := by
  obtain ⟨mid, heap, left, right, witness, first, second, cursor,
      leftRel, rightRel, state, leftArg, rightArg⟩ :=
    marshalPair sym target.wasmModule a b (iterateCost b a count) (by
      simpa [iterateInputBytes, Nat.add_assoc] using room)
  have ready : Ready (pairRuntime a b) witness (replaceHeap
      (initialStore sym target.wasmModule unifiedProvider) heap) := by
    refine ⟨state.related, state.clear, state.installed, state.tables.descriptors, ?_⟩
    exact ⟨state.budget.cursorPositive, by
      have enough := state.budget.endWithinAddressSpace
      omega⟩
  have remaining : heap.heapCursor + iterateCost b a count ≤ wordModulus := by
    rw [cursor]
    simpa [iterateInputBytes, Nat.add_assoc] using room
  have oneShort : wordModulus < heap.heapCursor + iterateCost b a count +
      affineBytes (iterateValue b a count) b := by
    rw [cursor]
    simpa [iterateInputBytes, Nat.add_assoc] using short
  obtain ⟨last, msg, failedAt, stopped⟩ :=
    firstFailure_after_successful_iterations (AffineMachine.capturedAffineLayout compiled)
      ready leftArg rightArg leftRel rightRel remaining oneShort
  have failedCursor : heap.heapCursor + iterateCost b a count =
      heapBase + naturalAllocationBytes a + naturalAllocationBytes b + iterateCost b a count := by
    rw [cursor]
  refine ⟨last, ?_, ?_⟩
  · rw [← failedCursor]
    simpa [replaceHeap] using failedAt
  · simp only [evaluateIterations?, first, Except.toOption, Bind.bind,
      Option.bind_some, second, stopped]

theorem repeatExecutable_failureAfterPrefix {sym : Fir.Wasm.Module}
    {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts}
    {paid requested a b : Nat}
    (compiled : Compiles capturedAffineNat sym target hosts)
    (room : heapBase + iterateInputBytes a b paid ≤ wordModulus)
    (short : wordModulus < heapBase + iterateInputBytes a b paid +
      affineBytes (iterateValue b a paid) b)
    (covers : paid + 1 ≤ requested) :
    ∃ last,
      FailedAt (heapBase + naturalAllocationBytes a + naturalAllocationBytes b +
        iterateCost b a paid) (iterateValue b a paid) b last
        ((clearFailure (initialStore sym target.wasmModule unifiedProvider)).host.runtime.trace.size +
          3 * paid) ∧
      evaluateIterations? sym target hosts requested a b = none := by
  obtain ⟨mid, heap, left, right, witness, first, second, cursor,
      leftRel, rightRel, state, leftArg, rightArg⟩ :=
    marshalPair sym target.wasmModule a b (iterateCost b a paid) (by
      simpa [iterateInputBytes, Nat.add_assoc] using room)
  have ready : Ready (pairRuntime a b) witness (replaceHeap
      (initialStore sym target.wasmModule unifiedProvider) heap) := by
    refine ⟨state.related, state.clear, state.installed, state.tables.descriptors, ?_⟩
    exact ⟨state.budget.cursorPositive, by
      have enough := state.budget.endWithinAddressSpace
      omega⟩
  have remaining : heap.heapCursor + iterateCost b a paid ≤ wordModulus := by
    rw [cursor]
    simpa [iterateInputBytes, Nat.add_assoc] using room
  have oneShort : wordModulus < heap.heapCursor + iterateCost b a paid +
      affineBytes (iterateValue b a paid) b := by
    rw [cursor]
    simpa [iterateInputBytes, Nat.add_assoc] using short
  obtain ⟨last, msg, failedAt, stopped⟩ :=
    firstFailure_after_successful_iterations_for_more
      (AffineMachine.capturedAffineLayout compiled) ready leftArg rightArg leftRel rightRel
      remaining oneShort covers
  have failedCursor : heap.heapCursor + iterateCost b a paid =
      heapBase + naturalAllocationBytes a + naturalAllocationBytes b + iterateCost b a paid := by
    rw [cursor]
  refine ⟨last, ?_, ?_⟩
  · rw [← failedCursor]
    simpa [replaceHeap] using failedAt
  · simp only [evaluateIterations?, first, Except.toOption, Bind.bind,
      Option.bind_some, second, stopped]

/-- With the two input objects already representable, the closed runner
returns a value exactly when every requested invocation fits. -/
theorem evaluateIterations_iff {sym : Fir.Wasm.Module}
    {target : FirTalos.AdaptedModule} {hosts : ResolvedHosts} {count a b : Nat}
    (compiled : Compiles capturedAffineNat sym target hosts)
    (inputFits : heapBase + naturalAllocationBytes a + naturalAllocationBytes b ≤ wordModulus) :
    evaluateIterations? sym target hosts count a b = some (iterateValue b a count) ↔
      heapBase + iterateInputBytes a b count ≤ wordModulus := by
  constructor
  · intro ran
    by_contra tooLarge
    have cursorFits :
        heapBase + naturalAllocationBytes a + naturalAllocationBytes b ≤ wordModulus := inputFits
    have costShort : wordModulus <
        (heapBase + naturalAllocationBytes a + naturalAllocationBytes b) +
          iterateCost b a count := by
      simp [iterateInputBytes, Nat.add_assoc] at tooLarge
      omega
    obtain ⟨paid, before, fits, fails⟩ :=
      firstUnfitIteration b a
        (heapBase + naturalAllocationBytes a + naturalAllocationBytes b) count
        cursorFits costShort
    have prefixRoom : heapBase + iterateInputBytes a b paid ≤ wordModulus := by
      simpa [iterateInputBytes, Nat.add_assoc] using fits
    have nextShort : wordModulus < heapBase + iterateInputBytes a b paid +
        affineBytes (iterateValue b a paid) b := by
      simpa [iterateInputBytes, Nat.add_assoc] using fails
    have failed := repeatExecutable_failureAfterPrefix (paid := paid) (requested := count)
      compiled prefixRoom nextShort (by omega)
    have stopped := failed.choose_spec.2
    have impossible : (none : Option Nat) = some (iterateValue b a count) :=
      stopped.symm.trans ran
    simp at impossible
  · exact evaluateIterations_success compiled

end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
