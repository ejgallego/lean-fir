import FirBlueprint.Targets.CapturedListAddition
import FirBlueprint.Targets.CapturedSumMachine
import FirBlueprint.Targets.CapturedSumState

/-! Classify both outcomes of the generated recursive sum at its exact
depth, including the first unsuccessful allocation if the input alone fits. -/

open Lean Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets.UnifiedFragment

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine

open private natWord immediateRelated from FirBlueprint.Targets.CoreFragmentPreservation
open private RuntimeExtension RuntimeExtension.refl RuntimeExtension.trans RuntimeExtension.next
  RuntimeExtension.natural TemporaryNat TemporaryNat.tagged TemporaryNat.argument
  TemporaryNat.afterExtension TemporaryNat.release TemporaryNat.survivesOlderRelease
  TemporaryNat.lowerFloor TemporaryNat.heapBelow ReleaseFrame.extension additionTemporary
  additionExtension from FirBlueprint.Targets.CapturedRealAlgorithms

variable {m : Wasm.Module} {env : Wasm.HostEnv Host} {rt : RuntimeState}
  {w : RefinementWitness} {st : Wasm.Store Host} {input : Value} {word : Word32}
  {xs : List Nat} {n : Nat}

theorem adds :
  ∀ {rt w st a b x y u v}, Ready rt w st →
    NatArgument rt x a → NatArgument rt y b →
    ValueRel w .tobject (.word32 u) x → ValueRel w .tobject (.word32 v) y →
    let call := (externalFn natAddExternalOperation .tobject).invoke st
      [physicalOfLane (.word32 u), physicalOfLane (.word32 v)]
    (∃ next last ans, call = .Return [physicalOfLane (.word32 ans)] last ∧
      w.Extends next ∧ Ready (NatFragment.additionRuntime rt x y (a + b)) next last ∧
      ValueRel next .tobject (.word32 ans) (literal rt (.nat (a + b))).2 ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor +
        naturalAllocationBytes (a + b)) ∨
    (∃ last msg, call = .Trap last msg ∧
      last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor ∧
      let requested := st.host.runtime.heap.heapCursor + naturalAllocationBytes (a + b)
      wordModulus < requested ∧
      last.host.failure? = some (.runtime (.target (.memory (.addressSpaceExhausted requested))))) := by
  intro rt w st a b x y u v ready left right ru rv
  rcases additionHostDichotomy ready.related ready.installed ru rv left right ready.budget with
    ⟨unpaid, trapEq⟩ | ⟨last, ans, next, call, cursor, bound, related, grows, val, clean, installed, desc⟩
  · have short : wordModulus < st.host.runtime.heap.heapCursor + naturalAllocationBytes (a + b) :=
      Nat.lt_of_not_ge (fun h => unpaid ⟨ready.budget.cursorPositive, h⟩)
    exact .inr ⟨_, _, trapEq, rfl, short, rfl⟩
  · have budget : last.host.runtime.heap.AddressSpaceBudget 0 := by
      have := ready.budget.cursorPositive
      exact ⟨by omega, bound⟩
    exact .inl ⟨next, last, ans, call, grows,
      ⟨related, clean, installed, desc.trans (ready.descriptors.trans grows.closureDescriptors.symm),
       budget⟩, val, cursor⟩

def Outcome (m : Wasm.Module) (env : Wasm.HostEnv Host) (rt : RuntimeState)
    (w : RefinementWitness) (st : Wasm.Store Host) (word : Word32) (xs : List Nat) : Prop :=
  let run := Wasm.run (3 * xs.length + 2) m 6 st [physicalOfLane (.word32 word)] env
  (∃ after next last answer value,
    run = .Success [physicalOfLane (.word32 answer)] last ∧
    w.Extends next ∧ Ready after next last ∧ RuntimeExtension rt after ∧
    TemporaryNat rt.nextLocation after value xs.sum ∧
    ValueRel next .tobject (.word32 answer) value ∧
    last.host.runtime.heap.heapCursor = st.host.runtime.heap.heapCursor + sumBytes xs) ∨
  (∃ last msg, run = .Trap last msg ∧ FailedAt st.host.runtime.heap.heapCursor xs last)

theorem outcome (layout : Layout true m env) (imports : SumImports m env)
    (state : Ready rt w st)
    (list : EncodedNatList rt input xs)
    (operand : ValueRel w .tobject (.word32 word) input) :
    Outcome m env rt w st word xs := by
  induction xs generalizing input word with
  | nil =>
    cases list
    have read := getTag_read state.related state.clean operand
      (show getTag rt (.object (.tagged 0)) = .ok 0 by rfl)
    exact .inl ⟨rt, w, st, natWord 0 (by decide), .object (.tagged 0),
      nil layout imports read (zero state), .refl _, state, RuntimeExtension.refl _,
      TemporaryNat.tagged 0, immediateRelated w (by decide), rfl⟩
  | cons n xs ih =>
    have tag : getTag rt input = .ok 1 := by cases list with | cons h => exact h
    have read := getTag_read state.related state.clean operand tag
    obtain ⟨head, tail, rest, first, second, spine, repr, value, natural, headRel⟩ :=
      cons_read_projections state.related state.clean operand list
    unfold Outcome
    rw [List.length_cons, show 3 * (xs.length + 1) + 2 = 3 * xs.length + 2 + 3 by omega]
    rcases ih spine repr with
      ⟨mid, midW, midSt, rhs, tmp, ran, ext, ready, growth, temp, rhsRel, cursor⟩ |
      ⟨last, msg, trap, failure⟩
    · have a := RuntimeExtension.natural growth state.related.heap.locationsBeforeNext natural
      rcases adds ready a (TemporaryNat.argument temp) (headRel.witnessExtension ext) rhsRel with
        ⟨next, added, ans, call, grows, after, ansRel, used⟩ | ⟨last, msg, call, same, short, fault⟩
      · have midFresh := ready.related.heap.locationsBeforeNext
        have allocated := additionExtension mid value tmp (n + xs.sum)
        obtain ⟨final, dec, frame, old⟩ := TemporaryNat.release (TemporaryNat.afterExtension temp midFresh allocated)
        have kept := TemporaryNat.survivesOlderRelease (additionTemporary mid value tmp (n + xs.sum))
          frame (TemporaryNat.heapBelow temp midFresh)
        obtain ⟨last, released, valid, same⟩ := release after (rhsRel.witnessExtension grows) dec
        refine .inl ⟨final, next, last, ans, _, success layout imports read first second ran call released,
          ext.trans grows, valid, ReleaseFrame.extension (RuntimeExtension.trans growth allocated) frame old, ?_, ansRel, ?_⟩
        · rw [List.sum_cons]
          exact TemporaryNat.lowerFloor kept (RuntimeExtension.next growth)
        · rw [same, used, cursor, sumBytes, Nat.add_assoc]
      · refine .inr ⟨last, msg, addTrap layout imports read first second ran call, [], n, xs, rfl,
          same.trans cursor, ?_, ?_⟩
        · rw [same]
          exact ready.budget.endWithinAddressSpace
        · rw [same]
          exact ⟨short, fault⟩
    · exact .inr ⟨last, msg, suffixTrap layout read first second trap, failure.cons n⟩

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry.SumMachine
