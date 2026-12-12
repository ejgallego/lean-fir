import FirBlueprint.Targets.CapturedRealAlgorithms

/-! The captured source list fixture is a well-formed encoded natural list
for every 32-bit natural payload. Adding a cons cell preserves reads of the
tail spine already built in the smaller fixture. -/

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Impure Fir.Wasm.Concrete
open FirBlueprint.Targets
open FirBlueprint.Targets.CoreFragment
open FirBlueprint.Targets.CapturedRealAlgorithms
open private fixtureRuntime fixtureInput fixtureNext
  from FirBlueprint.Targets.CapturedRealAlgorithms
open private consInfo natValue
  from FirBlueprint.Targets.CoreFragmentPreservation
open private freshCtorTag freshCtorField
  from FirBlueprint.Targets.CapturedObjectFamilyPrograms
open private CellsBefore RuntimeExtension RuntimeExtension.mk RuntimeExtension.live
  RuntimeExtension.natural RuntimeExtension.lookup RuntimeExtension.next
  from FirBlueprint.Targets.CapturedRealAlgorithms

namespace FirBlueprint.Targets.CapturedRealAlgorithms

private theorem tagOfExtension {before after : RuntimeState}
    (extension : RuntimeExtension before after) (fresh : CellsBefore before)
    {input : Value} {tag : Nat} (read : getTag before input = .ok tag) :
    getTag after input = .ok tag := by
  cases input with
  | object reference =>
      cases reference with
      | tagged payload => simpa [getTag] using read
      | heap location =>
          cases found : getLiveCell before location with
          | error fault =>
              simp [getTag, found, Bind.bind, Except.bind, pure, Except.pure] at read
          | ok cell =>
              have live := RuntimeExtension.live extension fresh found
              simpa [getTag, found, live] using read
  | scalar value => simpa [getTag] using read
  | usize value => simpa [getTag] using read
  | erased => simp [getTag] at read
  | reuseToken _ => simp [getTag] at read

private theorem fieldOfExtension {before after : RuntimeState}
    (extension : RuntimeExtension before after) (fresh : CellsBefore before)
    {input : Value} {index : Nat} {value : Value}
    (read : getObjectField before input index = .ok value) :
    getObjectField after input index = .ok value := by
  cases input with
  | object reference =>
      cases reference with
      | tagged payload =>
          simp [getObjectField, getConstructor, Bind.bind, Except.bind, pure, Except.pure,
            throw, MonadExceptOf.throw, Except.error] at read
      | heap location =>
          cases found : getLiveCell before location with
          | error fault =>
              simp [getObjectField, getConstructor, found, Bind.bind, Except.bind, pure,
                Except.pure, throw, MonadExceptOf.throw, Except.error] at read
          | ok cell =>
              have live := RuntimeExtension.live extension fresh found
              simpa [getObjectField, getConstructor, found, live] using read
  | scalar value => simp [getObjectField, getConstructor, Bind.bind, Except.bind, pure,
      Except.pure, throw, MonadExceptOf.throw, Except.error] at read
  | usize value => simp [getObjectField, getConstructor, Bind.bind, Except.bind, pure,
      Except.pure, throw, MonadExceptOf.throw, Except.error] at read
  | erased => simp [getObjectField, getConstructor, Bind.bind, Except.bind, pure,
      Except.pure, throw, MonadExceptOf.throw, Except.error] at read
  | reuseToken _ => simp [getObjectField, getConstructor, Bind.bind, Except.bind, pure,
      Except.pure, throw, MonadExceptOf.throw, Except.error] at read

private def weakenEncodedNatList {before after : RuntimeState}
    (extension : RuntimeExtension before after) (fresh : CellsBefore before) :
    {input : Value} → {xs : List Nat} → EncodedNatList before input xs →
      EncodedNatList after input xs
  | _, _, .nil => .nil
  | _, _, .cons tag head tail natural rest =>
      .cons (tagOfExtension extension fresh tag) (fieldOfExtension extension fresh head)
        (fieldOfExtension extension fresh tail)
        (RuntimeExtension.natural extension fresh natural) (weakenEncodedNatList extension fresh rest)

private theorem fixtureConsExtension (n : Nat) (xs : List Nat) :
    RuntimeExtension (fixtureRuntime xs) (fixtureRuntime (n :: xs)) := by
  have next : (fixtureRuntime xs).nextLocation ≤ (fixtureRuntime (n :: xs)).nextLocation := by
    rw [fixtureNext, fixtureNext]
    simp
  have lookup : ∀ location, location < (fixtureRuntime xs).nextLocation →
      findCell? (fixtureRuntime (n :: xs)).heap location = findCell? (fixtureRuntime xs).heap location := by
    intro location below
    have different : (fixtureRuntime xs).nextLocation ≠ location := (Nat.ne_of_lt below).symm
    simpa [fixtureRuntime, semanticConstructorResult, findCell?, different]
  exact RuntimeExtension.mk next lookup

private theorem fixtureCellsBefore (xs : List Nat) :
    CellsBefore (fixtureRuntime xs) := by
  induction xs with
  | nil =>
      intro location cell found
      simp [CellsBefore, fixtureRuntime, findCell?] at found
  | cons n xs ih =>
      intro location cell found
      have oldCursor : (fixtureRuntime xs).nextLocation = xs.length := fixtureNext xs
      have newCursor : (fixtureRuntime (n :: xs)).nextLocation = xs.length + 1 := by
        simpa using fixtureNext (n :: xs)
      by_cases atNew : location = (fixtureRuntime xs).nextLocation
      · rw [newCursor]
        rw [oldCursor] at atNew
        rw [atNew]
        exact Nat.lt_succ_self _
      · have different : (fixtureRuntime xs).nextLocation ≠ location := by
          intro equal
          exact atNew equal.symm
        have old : findCell? (fixtureRuntime xs).heap location = some cell := by
          simpa [fixtureRuntime, semanticConstructorResult, findCell?, different] using found
        have oldBelow := ih location cell old
        rw [oldCursor] at oldBelow
        rw [newCursor]
        exact Nat.lt_succ_of_lt oldBelow

theorem fixtureLocationsBeforeNext (xs : List Nat) :
    ∀ location cell, findCell? (fixtureRuntime xs).heap location = some cell →
      location < (fixtureRuntime xs).nextLocation :=
  fixtureCellsBefore xs

theorem fixtureEncodedNatList (xs : List Nat)
    (small : ∀ n ∈ xs, n ≤ 4294967295) :
    EncodedNatList (fixtureRuntime xs) (fixtureInput xs) xs := by
  induction xs with
  | nil => exact .nil
  | cons n xs ih =>
      have tailSmall : ∀ m ∈ xs, m ≤ 4294967295 := by
        intro m member
        exact small m (List.mem_cons_of_mem _ member)
      have tailEncoding := weakenEncodedNatList (fixtureConsExtension n xs)
        (fixtureCellsBefore xs) (ih tailSmall)
      have tag : getTag (fixtureRuntime (n :: xs)) (fixtureInput (n :: xs)) = .ok 1 := by
        have consTag : consInfo.cidx = 1 := rfl
        change getTag (semanticConstructorResult (fixtureRuntime xs) consInfo
          #[natValue n, fixtureInput xs]) (.object (.heap xs.length)) = .ok 1
        simpa only [fixtureNext, consTag] using
          (freshCtorTag (fixtureRuntime xs) consInfo #[natValue n, fixtureInput xs])
      have head : getObjectField (fixtureRuntime (n :: xs))
          (fixtureInput (n :: xs)) 0 = .ok (natValue n) := by
        change getObjectField (semanticConstructorResult (fixtureRuntime xs) consInfo
          #[natValue n, fixtureInput xs]) (.object (.heap xs.length)) 0 = .ok (natValue n)
        simpa only [fixtureNext] using
          (freshCtorField (fixtureRuntime xs) consInfo #[natValue n, fixtureInput xs] 0 (by simp))
      have tail : getObjectField (fixtureRuntime (n :: xs))
          (fixtureInput (n :: xs)) 1 = .ok (fixtureInput xs) := by
        change getObjectField (semanticConstructorResult (fixtureRuntime xs) consInfo
          #[natValue n, fixtureInput xs]) (.object (.heap xs.length)) 1 = .ok (fixtureInput xs)
        simpa only [fixtureNext] using
          (freshCtorField (fixtureRuntime xs) consInfo #[natValue n, fixtureInput xs] 1 (by simp))
      have finite : n < UInt64.size := by
        have bound : 4294967295 < UInt64.size := by decide
        have member : n ∈ n :: xs := by simp
        exact Nat.lt_of_le_of_lt (small n member) bound
      have natural : NatArgument (fixtureRuntime (n :: xs)) (natValue n) n := by
        simpa only [natValue, UInt64.toNat_ofNat_of_lt' finite] using
          (NatArgument.tagged (before := fixtureRuntime (n :: xs)) (UInt64.ofNat n))
      refine EncodedNatList.cons (input := fixtureInput (n :: xs))
        (headValue := natValue n) (tailValue := fixtureInput xs)
        tag head tail natural tailEncoding

end FirBlueprint.Targets.CapturedRealAlgorithms
