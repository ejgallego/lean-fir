import FirBlueprint.Targets.CapturedLengthSpine

/-! Heap references read from a constructor precede the fresh cursor. -/

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure

namespace FirBlueprint.Targets.CapturedRealAlgorithms

variable {s : RuntimeState} {heap : MemoryState} {w : RefinementWitness}

theorem projectedBefore {input : Value} {i l : Nat} (related : LiveHeapRel heap w s)
    (field : getObjectField s input i = .ok (.object (.heap l))) : l < s.nextLocation := by
  cases input <;> try contradiction
  case object ref =>
    cases ref with
    | tagged => contradiction
    | heap receiver =>
      cases lookup : getConstructor s (.object (.heap receiver)) with
      | error => simp [getObjectField, lookup, Bind.bind, Except.bind] at field
      | ok triple =>
        obtain ⟨_, cell, obj⟩ := triple
        obtain ⟨rfl, found, live, ctor⟩ := Fir.LeanIR.Passes.ElimDead.getConstructor_heap_spec lookup
        obtain ⟨address, _, relation⟩ := related.semanticToConcrete _ _ found
        cases relation.live_of_eq_true live with
        | constructor _ eq objRel =>
          cases ctor.symm.trans eq
          have atField := (getObjectField_eq_ok_iff_of_cell _ _ _ _ _ _ found live ctor).mp field
          have lt := (Array.getElem?_eq_some_iff.mp atField).choose
          rw [objRel.semanticObjectFields] at lt
          obtain ⟨kind, slot, _⟩ := objRel.fieldKind lt
          obtain ⟨word, _, value⟩ := objRel.objectFields _ _ _ slot atField
          have mapped : HeapReferenceRel w word l := by
            cases value with
            | object h => exact h
            | tobject h => cases h with | heap h => exact h
          obtain ⟨location⟩ := mapped
          obtain ⟨_, existsCell, _⟩ := related.concreteToSemantic _ _ location
          exact related.locationsBeforeNext _ _ existsCell
        | closure h => cases h with | closure eq => cases ctor.symm.trans eq
        | boxed _ eq | natural _ eq | integer _ eq | string _ eq | array _ eq =>
          cases ctor.symm.trans eq

/-- Recursion cannot make a dangling head into a valid natural. -/
def HeadsBefore (s : RuntimeState) : Prop :=
  ∀ input l, getObjectField s input 0 = .ok (.object (.heap l)) → l < s.nextLocation

theorem headsBefore (related : LiveHeapRel heap w s) : HeadsBefore s :=
  fun _ _ => projectedBefore related

end FirBlueprint.Targets.CapturedRealAlgorithms
