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
open private RuntimeExtension RuntimeExtension.refl RuntimeExtension.trans
  RuntimeExtension.natural TemporaryNat.argument CellsBefore
  from FirBlueprint.Targets.CapturedRealAlgorithms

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

end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
