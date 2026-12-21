import FirTalos.ConcreteCompilerCorrectness

open Fir.Wasm Fir.LeanIR.Impure FirTalos.Concrete

namespace FirBlueprint.Targets

/-- Pointwise and inductive argument typing agree, with no assumptions
on any environment or target call. -/
theorem semanticValuesAtAbi_iff_forall_getElem
    {ks : List AbiKind} {vs : List Value} (hlen : ks.length = vs.length) :
    SemanticValuesAtAbi ks vs ↔
      ∀ (i : Nat) (hi : i < ks.length),
        SemanticValueAtAbi ks[i] (vs[i]'(hlen ▸ hi)) := by
  induction ks generalizing vs with
  | nil =>
      cases vs with
      | nil =>
          constructor
          · intro _ i hi
            cases hi
          · intro _
            exact .nil
      | cons _ _ => simp at hlen
  | cons k ks ih =>
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          constructor
          · intro h i hi
            cases h with
            | cons hhead hrest =>
                cases i with
                | zero => exact hhead
                | succ j =>
                    exact (ih hlen).mp hrest j (Nat.lt_of_succ_lt_succ hi)
          · intro h
            refine .cons (h 0 (Nat.zero_lt_succ _)) ?_
            exact (ih hlen).mpr fun j hj => h (j + 1) (Nat.succ_lt_succ hj)

/-- Use a precise row, including erased positions, at a more general
interface. Refinement runs from the values to the expected row. -/
theorem refineSemanticRow {actual expected : Array AbiKind} {vs : List Value}
    (typed : SemanticValuesAtAbi actual.toList vs)
    (fits : kindsRefine actual expected = true) :
    SemanticValuesAtAbi expected.toList vs := by
  have size : actual.size = expected.size := by
    simp only [kindsRefine, Bool.and_eq_true, beq_iff_eq] at fits
    exact fits.1
  have len : expected.toList.length = vs.length := by
    simpa only [Array.length_toList, size] using typed.length
  refine (semanticValuesAtAbi_iff_forall_getElem len).mpr ?_
  intro i hi
  have lt : i < actual.toList.length := by simpa only [Array.length_toList, size] using hi
  have arg := (semanticValuesAtAbi_iff_forall_getElem typed.length).mp typed i lt
  apply arg.ofRefines
  rw [Array.getElem_toList, Array.getElem_toList]
  exact kindsRefine_getElem fits (Array.getElem?_eq_getElem (by simpa using lt))
    (Array.getElem?_eq_getElem (by simpa using hi))

end FirBlueprint.Targets
