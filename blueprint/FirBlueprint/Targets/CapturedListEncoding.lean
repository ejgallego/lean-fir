import FirBlueprint.Targets.CapturedRealAlgorithms

/-! Construct a source heap for arbitrary natural payloads. Adding a cons cell preserves reads of the
tail spine already built in the smaller fixture. -/

open Lean Lean.Compiler Fir.LeanIR Fir.LeanIR.Impure Fir.Wasm.Concrete
open FirBlueprint.Targets
open FirBlueprint.Targets.CoreFragment
open FirBlueprint.Targets.CapturedRealAlgorithms
open private fixtureRuntime fixtureInput fixtureNext
  from FirBlueprint.Targets.CapturedRealAlgorithms
open private consInfo natValue
  from FirBlueprint.Targets.CoreFragmentPreservation
open private freshCtorTag freshCtorField nextAfterCtor naturalAfterCtor
  from FirBlueprint.Targets.CapturedObjectFamilyPrograms
open private CellsBefore literalFresh literalExtension RuntimeExtension RuntimeExtension.mk
  RuntimeExtension.trans RuntimeExtension.live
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
              simp [getTag, found, Bind.bind, Except.bind] at read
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
          simp [getObjectField, getConstructor, Bind.bind, Except.bind] at read
      | heap location =>
          cases found : getLiveCell before location with
          | error fault =>
              simp [getObjectField, getConstructor, found, Bind.bind, Except.bind] at read
          | ok cell =>
              have live := RuntimeExtension.live extension fresh found
              simpa [getObjectField, getConstructor, found, live] using read
  | scalar _ | usize _ | erased | reuseToken _ =>
      simp [getObjectField, getConstructor, Bind.bind, Except.bind] at read

private theorem weakenEncodedNatList {before after : RuntimeState}
    (extension : RuntimeExtension before after) (fresh : CellsBefore before) :
    {input : Value} → {xs : List Nat} → EncodedNatList before input xs →
      EncodedNatList after input xs
  | _, _, .nil => .nil
  | _, _, .cons tag head tail natural rest =>
      .cons (tagOfExtension extension fresh tag) (fieldOfExtension extension fresh head)
        (fieldOfExtension extension fresh tail)
        (RuntimeExtension.natural extension fresh natural) (weakenEncodedNatList extension fresh rest)

namespace ListEntry

/-- Process the tail first. A large head may take a source location
before the new cons cell, so use the cursor after the literal. -/
def image : List Nat → RuntimeState × Value
  | [] => ({}, natValue 0)
  | n :: ns =>
    let (rt, tail) := image ns
    let (mid, head) := literal rt (.nat n)
    (semanticConstructorResult mid consInfo #[head, tail], .object (.heap mid.nextLocation))

private theorem ctorExtension (rt : RuntimeState) (fields : Array Value) :
    RuntimeExtension rt (semanticConstructorResult rt consInfo fields) := by
  refine RuntimeExtension.mk (Nat.le_succ _) ?_
  intro loc below
  simp [semanticConstructorResult, findCell?, Nat.ne_of_gt below]

theorem image_encoded (xs : List Nat) :
    (∀ loc cell, findCell? (image xs).1.heap loc = some cell → loc < (image xs).1.nextLocation) ∧
    EncodedNatList (image xs).1 (image xs).2 xs := by
  induction xs with
  | nil => exact ⟨by simp [image, findCell?], .nil⟩
  | cons n xs ih =>
    let rt := (image xs).1
    let mid := (literal rt (.nat n)).1
    let fields := #[(literal rt (.nat n)).2, (image xs).2]
    have fresh := literalFresh rt n ih.1
    have ext := RuntimeExtension.trans (literalExtension rt n) (ctorExtension mid fields)
    exact ⟨nextAfterCtor mid consInfo fields fresh,
      .cons (freshCtorTag mid consInfo fields)
        (freshCtorField mid consInfo fields 0 (by rfl))
        (freshCtorField mid consInfo fields 1 (by rfl))
        (naturalAfterCtor (NatFragment.literalNatArgument rt n) fresh consInfo fields)
        (weakenEncodedNatList ext ih.1 ih.2)⟩

theorem image_fixture {xs : List Nat} (tag : ∀ n ∈ xs, n ≤ maxTaggedPayload) :
    image xs = (fixtureRuntime xs, fixtureInput xs) := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    have head := tag n (by simp)
    have tail := ih (fun m mem => tag m (List.mem_cons_of_mem _ mem))
    rw [image, tail]
    simp [literal, head, fixtureRuntime, fixtureInput, fixtureNext, natValue]

end ListEntry

theorem fixtureLocationsBeforeNext (xs : List Nat) :
    ∀ location cell, findCell? (fixtureRuntime xs).heap location = some cell →
      location < (fixtureRuntime xs).nextLocation := by
  induction xs with
  | nil => simp [fixtureRuntime, findCell?]
  | cons n xs ih => exact nextAfterCtor _ consInfo #[natValue n, fixtureInput xs] ih

theorem fixtureEncodedNatList (xs : List Nat)
    (small : ∀ n ∈ xs, n ≤ 4294967295) :
    EncodedNatList (fixtureRuntime xs) (fixtureInput xs) xs := by
  have tag : ∀ n ∈ xs, n ≤ maxTaggedPayload := fun n mem =>
    Nat.le_trans (small n mem) (by decide)
  simpa only [ListEntry.image_fixture tag] using (ListEntry.image_encoded xs).2

end FirBlueprint.Targets.CapturedRealAlgorithms
