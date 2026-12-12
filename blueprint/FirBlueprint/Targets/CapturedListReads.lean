import FirBlueprint.Targets.CapturedListEncoding

/-! Read-only host executions for the captured list's tag and object fields. -/

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Impure Fir.Wasm Fir.Wasm.Concrete
open FirTalos.Concrete FirTalos.Correctness
open FirBlueprint.Targets
open FirBlueprint.Targets.CoreFragment
open FirBlueprint.Targets.CapturedRealAlgorithms
open private clearFailure_eq from FirBlueprint.Targets.CoreFragmentUniversal

namespace FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry

private theorem clearFailure_of_clean {st : Wasm.Store Host}
    (clean : st.host.failure? = none) : clearFailure st = st := by
  exact clearFailure_eq clean

private theorem natArgument_object {runtime : RuntimeState} {value : Value} {n : Nat}
    (argument : NatArgument runtime value n) : ∃ ref, value = .object ref := by
  cases value with
  | object reference => exact ⟨reference, rfl⟩
  | scalar scalar => cases argument
  | usize value => cases argument
  | erased => cases argument
  | reuseToken token => cases argument

private theorem encodedNatList_object {runtime : RuntimeState} {value : Value} {xs : List Nat}
    (encoded : EncodedNatList runtime value xs) : ∃ ref, value = .object ref := by
  cases value with
  | object reference => exact ⟨reference, rfl⟩
  | scalar scalar =>
      cases encoded with
      | cons tag head tail natural rest =>
          simp [getObjectField, getConstructor, Bind.bind, Except.bind, pure, Except.pure,
            throw] at head
  | usize value =>
      cases encoded with
      | cons tag head tail natural rest =>
          simp [getObjectField, getConstructor, Bind.bind, Except.bind, pure, Except.pure,
            throw] at head
  | erased =>
      cases encoded with
      | cons tag head tail natural rest =>
          simp [getObjectField, getConstructor, Bind.bind, Except.bind, pure, Except.pure,
            throw] at head
  | reuseToken token =>
      cases encoded with
      | cons tag head tail natural rest =>
          simp [getObjectField, getConstructor, Bind.bind, Except.bind, pure, Except.pure,
            throw] at head

/-- A successful semantic tag read is returned by the concrete getTag host in
the full i64 lane. A clean host store remains unchanged. -/
theorem getTag_read {st : Wasm.Store Host} {w : RefinementWitness}
    {runtime : RuntimeState} {word : Word32} {input : Value} {tag : Nat}
    (related : ConcreteRuntimeRel st.host.runtime w runtime)
    (clean : st.host.failure? = none)
    (operand : ValueRel w .tobject (.word32 word) input)
    (tagged : getTag runtime input = .ok tag) :
    getTagFn.invoke st [physicalOfLane (.word32 word)] =
      .Return [.i64 (UInt64.ofNat tag)] st := by
  have ran := getTagStep_of_refines related operand tagged
  have clear := clearFailure_of_clean clean
  simpa [getTagFn, clear, physicalOfLane] using ran

/-- A well-formed encoded cons node can be read through both executable
projection imports. Neither call changes a clean host store, and the tail
word still represents the recursive source list. -/
theorem cons_read_projections {st : Wasm.Store Host} {w : RefinementWitness}
    {runtime : RuntimeState} {word : Word32} {input : Value} {n : Nat} {xs : List Nat}
    (related : ConcreteRuntimeRel st.host.runtime w runtime)
    (clean : st.host.failure? = none)
    (operand : ValueRel w .tobject (.word32 word) input)
    (list : EncodedNatList runtime input (n :: xs)) :
    ∃ headWord tailWord tailValue,
      (objectProjFn 0).invoke st [physicalOfLane (.word32 word)] =
        .Return [physicalOfLane (.word32 headWord)] st ∧
      (objectProjFn 1).invoke st [physicalOfLane (.word32 word)] =
        .Return [physicalOfLane (.word32 tailWord)] st ∧
      EncodedNatList runtime tailValue xs ∧
      ValueRel w .tobject (.word32 tailWord) tailValue ∧
      ∃ headValue, NatArgument runtime headValue n ∧
        ValueRel w .tobject (.word32 headWord) headValue := by
  cases list with
  | @cons _ headValue tailValue _ _ _ head tail natural rest =>
      obtain ⟨headRef, headEq⟩ := natArgument_object natural
      obtain ⟨tailRef, tailEq⟩ := encodedNatList_object rest
      obtain ⟨headWord, headRan, headRelated⟩ := objectProjectionHostStep related operand
        (by simpa [headEq] using head)
      obtain ⟨tailWord, tailRan, tailRelated⟩ := objectProjectionHostStep related operand
        (by simpa [tailEq] using tail)
      have clear := clearFailure_of_clean clean
      refine ⟨headWord, tailWord, tailValue, ?_, ?_, rest, ?_, ?_⟩
      · simpa [clear] using headRan
      · simpa [clear] using tailRan
      · simpa [tailEq] using tailRelated
      · exact ⟨headValue, natural, by simpa [headEq] using headRelated⟩

end FirBlueprint.Targets.CapturedRealAlgorithms.ListEntry
