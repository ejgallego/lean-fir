import FirBlueprint.Targets.CapturedAffineMachine
import FirBlueprint.Targets.CapturedNaturalHost
import FirBlueprint.Targets.CapturedAffineFailure
import FirBlueprint.Targets.CapturedLengthSpine

/-! Execute the captured affine export from a ready host state when its
three mathematical additions fit in the remaining wasm32 address space. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.CapturedCorePrograms FirBlueprint.Targets.UnifiedFragment
open FirBlueprint.Targets.NatFragment
open FirBlueprint.Targets.CapturedRealAlgorithms.NaturalHost
open private immediateRelated natWord natValue from FirBlueprint.Targets.CoreFragmentPreservation
open private RuntimeExtension RuntimeExtension.refl RuntimeExtension.trans RuntimeExtension.next
  RuntimeExtension.natural
  TemporaryNat TemporaryNat.tagged TemporaryNat.argument TemporaryNat.afterExtension
  TemporaryNat.release TemporaryNat.survivesRelease TemporaryNat.survivesOlderRelease
  TemporaryNat.lowerFloor TemporaryNat.heapBelow ReleaseFrame.extension additionTemporary additionExtension
  CellsBefore
  from FirBlueprint.Targets.CapturedRealAlgorithms

namespace FirBlueprint.Targets.CapturedRealAlgorithms.Affine

def SuccessOutcome (m : Wasm.Module) (env : Wasm.HostEnv Host)
    (rt : RuntimeState) (w : RefinementWitness) (st : Wasm.Store Host)
    (left right : Word32) (a b : Nat) : Prop :=
  ∃ final next last answer value,
    Wasm.run 1 m 3 st
      [physicalOfLane (.word32 right), physicalOfLane (.word32 left)] env =
        .Success [physicalOfLane (.word32 answer)] last ∧
    w.Extends next ∧ Ready final next last ∧ RuntimeExtension rt final ∧
    TemporaryNat rt.nextLocation final value ((a + b) + (a + 1)) ∧
    ValueRel next .tobject (.word32 answer) value ∧
    last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + affineBytes a b ∧
    last.host.runtime.trace.size = st.host.runtime.trace.size + 3 ∧
    decodeResult? last [physicalOfLane (.word32 answer)] = some ((a + b) + (a + 1))

theorem successful_execution {m : Wasm.Module} {env : Wasm.HostEnv Host}
    {rt : RuntimeState} {w : RefinementWitness} {st : Wasm.Store Host}
    {x y : Value} {a b : Nat} {left right : Word32}
    (layout : AffineMachine.Layout m env)
    (ready : Ready rt w st)
    (leftArg : NatArgument rt x a) (rightArg : NatArgument rt y b)
    (leftRel : ValueRel w .tobject (.word32 left) x)
    (rightRel : ValueRel w .tobject (.word32 right) y)
    (room : st.host.runtime.heap.heapCursor + affineBytes a b ≤ wordModulus) :
    SuccessOutcome m env rt w st left right a b := by
  unfold SuccessOutcome
  let firstBytes := naturalAllocationBytes (a + b)
  let secondBytes := naturalAllocationBytes (a + 1)
  let thirdBytes := naturalAllocationBytes ((a + b) + (a + 1))
  have roomParts : st.host.runtime.heap.heapCursor + firstBytes +
      (secondBytes + thirdBytes) ≤ wordModulus := by
    simpa [firstBytes, secondBytes, thirdBytes, affineBytes,
      show naturalAllocationBytes 1 = 0 by rfl, ← Nat.add_assoc] using room
  have firstFits : st.host.runtime.heap.heapCursor + firstBytes ≤ wordModulus := by omega
  rcases adds ready leftArg rightArg leftRel rightRel with
    ⟨w₁, firstState, sumWord, firstCall, ext₁, ready₁, sumRel, used₁, event₁⟩ |
    ⟨last₁, msg₁, firstTrap, same₁, trace₁, short₁, failure₁⟩
  · have smallOne : (1 : Nat) ≤ maxImmediatePayload := by decide
    let oneWord : Word32 := natWord 1 smallOne
    let oneValue : Value := natValue 1
    have literalCall := immediate ready₁ 1 (by decide)
    have again := RuntimeExtension.natural (additionExtension rt x y (a + b))
      ready.related.heap.locationsBeforeNext leftArg
    have oneArg : NatArgument (NatFragment.additionRuntime rt x y (a + b)) oneValue 1 := by
      exact .tagged 1
    have oneRel : ValueRel w₁ .tobject (.word32 oneWord) oneValue := by
      change ValueRel w₁ .tobject (.word32 (natWord 1 smallOne)) (natValue 1)
      exact immediateRelated w₁ (n := 1) smallOne
    have secondFits : firstState.host.runtime.heap.heapCursor + secondBytes ≤ wordModulus := by
      rw [used₁]
      omega
    rcases adds ready₁ again oneArg (leftRel.witnessExtension ext₁) oneRel with
      ⟨w₂, secondState, secondWord, secondCall, ext₂, ready₂, secondRel, used₂, event₂⟩ |
      ⟨last₂, msg₂, secondTrap, same₂, trace₂, short₂, failure₂⟩
    · have firstFresh : CellsBefore (NatFragment.additionRuntime rt x y (a + b)) :=
        ready₁.related.heap.locationsBeforeNext
      have firstTemp := additionTemporary rt x y (a + b)
      have firstToSecond := additionExtension
        (NatFragment.additionRuntime rt x y (a + b)) x oneValue (a + 1)
      have firstAtSecond := TemporaryNat.afterExtension firstTemp firstFresh firstToSecond
      have secondTemp := additionTemporary
        (NatFragment.additionRuntime rt x y (a + b)) x oneValue (a + 1)
      have thirdFits : secondState.host.runtime.heap.heapCursor + thirdBytes ≤ wordModulus := by
        rw [used₂, used₁]
        omega
      rcases adds ready₂ (TemporaryNat.argument firstAtSecond)
          (TemporaryNat.argument secondTemp) (sumRel.witnessExtension ext₂) secondRel with
        ⟨w₃, thirdState, resultWord, thirdCall, ext₃, ready₃, resultRel,
          used₃, event₃⟩ |
        ⟨last₃, msg₃, thirdTrap, same₃, trace₃, short₃, failure₃⟩
      · let secondRuntime := NatFragment.additionRuntime
          (NatFragment.additionRuntime rt x y (a + b)) x oneValue (a + 1)
        let firstValue := (literal rt (.nat (a + b))).2
        let secondValue := (literal (NatFragment.additionRuntime rt x y (a + b))
          (.nat (a + 1))).2
        let finalRuntime := NatFragment.additionRuntime secondRuntime firstValue secondValue
          ((a + b) + (a + 1))
        let resultValue := (literal secondRuntime (.nat ((a + b) + (a + 1)))).2
        have firstFresh : CellsBefore (NatFragment.additionRuntime rt x y (a + b)) :=
          ready₁.related.heap.locationsBeforeNext
        have secondFresh : CellsBefore secondRuntime := ready₂.related.heap.locationsBeforeNext
        have firstAtFinal := TemporaryNat.afterExtension firstAtSecond secondFresh
          (additionExtension secondRuntime firstValue secondValue ((a + b) + (a + 1)))
        have secondAtFinal := TemporaryNat.afterExtension secondTemp secondFresh
          (additionExtension secondRuntime firstValue secondValue ((a + b) + (a + 1)))
        have resultTemp := additionTemporary secondRuntime firstValue secondValue
          ((a + b) + (a + 1))
        obtain ⟨releasedOne, decOne, frameOne, oldOne⟩ := TemporaryNat.release secondAtFinal
        have firstAtReleased := TemporaryNat.survivesRelease firstAtFinal secondAtFinal frameOne
          (TemporaryNat.heapBelow firstTemp firstFresh)
        obtain ⟨final, decSum, frameSum, oldSum⟩ := TemporaryNat.release firstAtReleased
        have resultAtReleased := TemporaryNat.survivesOlderRelease resultTemp frameOne
          (TemporaryNat.heapBelow secondTemp secondFresh)
        have resultAtFinal := TemporaryNat.survivesOlderRelease resultAtReleased frameSum
          (TemporaryNat.heapBelow firstAtSecond secondFresh)
        have ext₂₃ := ext₂.trans ext₃
        have readyFinal : Ready finalRuntime w₃ thirdState := by
          simpa [finalRuntime, secondRuntime, firstValue, secondValue] using ready₃
        obtain ⟨releasedOneState, releaseOne, readyReleased, cursorOne, traceOne⟩ :=
          NaturalHost.release readyFinal (secondRel.witnessExtension ext₃) (by
            simpa [finalRuntime, secondRuntime] using decOne)
        obtain ⟨finalState, releaseSum, finalReady, cursorSum, traceSum⟩ :=
          NaturalHost.release readyReleased (sumRel.witnessExtension ext₂₃) decSum
        have ext₁₂₃ := ext₁.trans ext₂₃
        have extensionBeforeRelease : RuntimeExtension rt finalRuntime :=
          RuntimeExtension.trans (additionExtension rt x y (a + b))
            (RuntimeExtension.trans firstToSecond
              (additionExtension secondRuntime firstValue secondValue ((a + b) + (a + 1))))
        have oldOneFromInitial : ∀ loc, loc < rt.nextLocation →
            findCell? releasedOne.heap loc = findCell? finalRuntime.heap loc := by
          intro loc below
          exact oldOne loc (Nat.lt_of_lt_of_le below
            (RuntimeExtension.next (additionExtension rt x y (a + b))))
        have finalExtension : RuntimeExtension rt final := by
          exact ReleaseFrame.extension
            (ReleaseFrame.extension extensionBeforeRelease frameOne oldOneFromInitial)
            frameSum oldSum
        have successRun := AffineMachine.success layout firstCall literalCall secondCall
          thirdCall releaseOne releaseSum
        have cursor : finalState.host.runtime.heap.heapCursor =
            st.host.runtime.heap.heapCursor + affineBytes a b := by
          rw [cursorSum, cursorOne, used₃, used₂, used₁, affineBytes]
          simp only [show naturalAllocationBytes 1 = 0 by rfl]
          omega
        have events : finalState.host.runtime.trace.size = st.host.runtime.trace.size + 3 := by
          rw [traceSum, traceOne, event₃, event₂, event₁]
        have resultRelFinal : ValueRel w₃ .tobject (.word32 resultWord) resultValue := by
          simpa [resultValue, secondRuntime] using resultRel
        have post : RefinedReturnPost final resultValue .tobject [] finalState
            [physicalOfLane (.word32 resultWord)] := by
          refine ⟨w₃, physicalOfLane (.word32 resultWord), finalReady.related,
            finalReady.clean, ?_, rfl⟩
          exact .word32 resultRelFinal
        have decoded := decodedResult (TemporaryNat.argument resultAtFinal) post
        have initialToSecond : RuntimeExtension rt secondRuntime :=
          RuntimeExtension.trans (additionExtension rt x y (a + b)) firstToSecond
        have resultAtOriginal := TemporaryNat.lowerFloor resultAtFinal
          (RuntimeExtension.next initialToSecond)
        refine ⟨final, w₃, finalState, resultWord, resultValue, successRun,
          ext₁₂₃, finalReady, finalExtension, resultAtOriginal, resultRelFinal, cursor, events,
          decoded⟩
      · have fit : secondState.host.runtime.heap.heapCursor +
            naturalAllocationBytes ((a + b) + (a + 1)) ≤ wordModulus := by
          simpa [thirdBytes] using thirdFits
        exact False.elim (Nat.not_lt_of_ge fit short₃)
    · have fit : firstState.host.runtime.heap.heapCursor + naturalAllocationBytes (a + 1) ≤
          wordModulus := by
        simpa [secondBytes] using secondFits
      exact False.elim (Nat.not_lt_of_ge fit short₂)
  · have fit : st.host.runtime.heap.heapCursor + naturalAllocationBytes (a + b) ≤
        wordModulus := by
      simpa [firstBytes] using firstFits
    exact False.elim (Nat.not_lt_of_ge fit short₁)

end FirBlueprint.Targets.CapturedRealAlgorithms.Affine
