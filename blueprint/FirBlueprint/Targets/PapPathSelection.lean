import FirTalos.ConcreteClosureDispatch

open Lean
open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem matched_details_of_ne_zero
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {closureId : FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {witness : RefinementWitness}
    {runtime : RuntimeState}
    {location : Location}
    {cell : HeapCell}
    {function : Name}
    {arity : Nat}
    {captures : Array Value}
    (candidate :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address)
    (runtimeRelated :
      ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq :
      witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure function arity captures)
    (nonzero : candidate.matched ≠ 0) :
    candidate.matched = 1 ∧
      candidate.function = function ∧
      candidate.arity = arity ∧
      candidate.fixed = captures.size := by
  have hMatched :=
    candidate.matched_eq_of_refines runtimeRelated dispatchEq descriptorsEq
      mapped cellFound cellLive cellObjectEq
  cases hCond :
      (function == candidate.function && arity == candidate.arity &&
        captures.size == candidate.fixed) with
  | false =>
      simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hMatched
      exact False.elim (nonzero hMatched)
  | true =>
      simp only [hCond, ↓reduceIte] at hMatched
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      exact ⟨hMatched, hCond.1.1.symm, hCond.1.2.symm, hCond.2.symm⟩

private theorem list_find?_append_cons_of_prefix_false
    {α : Type} {p : α → Bool} {before suffix : List α} {chosen : α}
    (hBefore : ∀ x ∈ before, p x = false) (hChosen : p chosen = true) :
    (before ++ chosen :: suffix).find? p = some chosen := by
  induction before with
  | nil =>
      simp only [List.nil_append, List.find?_cons, hChosen]
  | cons head tail ih =>
      have hHead : p head = false := hBefore head List.mem_cons_self
      simp only [List.cons_append, List.find?_cons, hHead]
      exact ih (fun x hx => hBefore x (List.mem_cons_of_mem head hx))

/--
Filtering a list of resolved closure candidates by any target-name array that
retains the live semantic closure's function either leaves every candidate
nonmatching in both lists, or selects the exact same first matching candidate
with matching metadata and nonmatching prefix in both the full and filtered
lists. Neither declaration-name uniqueness nor existence of a matching
candidate is assumed.
-/
theorem closureCandidates_filter_selection_of_refines
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {closureId : FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {witness : RefinementWitness}
    {runtime : RuntimeState}
    {location : Location}
    {cell : HeapCell}
    {function : Name}
    {arity : Nat}
    {captures : Array Value}
    {names : Array Name}
    (cs : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (runtimeRelated :
      ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq :
      witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure function arity captures)
    (kept : names.contains function = true) :
    ((∀ c ∈ cs, c.matched = 0) ∧
        (∀ c ∈ cs.filter (fun c => names.contains c.function), c.matched = 0)) ∨
      ∃ before chosen suffix,
        cs = before ++ chosen :: suffix ∧
        (∀ c ∈ before, c.matched = 0) ∧
        chosen.matched = 1 ∧
        chosen.function = function ∧
        chosen.arity = arity ∧
        chosen.fixed = captures.size ∧
        cs.filter (fun c => names.contains c.function) =
          before.filter (fun c => names.contains c.function) ++
            chosen :: suffix.filter (fun c => names.contains c.function) ∧
        (∀ c ∈ before.filter (fun c => names.contains c.function),
          c.matched = 0) := by
  induction cs with
  | nil =>
      exact Or.inl ⟨by simp, by simp⟩
  | cons head tail ih =>
      by_cases hZero : head.matched = 0
      · rcases ih with ⟨hTailZero, _⟩ |
          ⟨before, chosen, suffix, hSplit, hBeforeZero, hMatched, hFn, hArity,
            hFixed, hFilterSplit, hBeforeFilterZero⟩
        · refine Or.inl ⟨?_, ?_⟩
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hMem
            · exact hZero
            · exact hTailZero c hMem
          · intro c hc
            have hMem : c ∈ head :: tail := (List.mem_filter.mp hc).1
            rcases List.mem_cons.mp hMem with rfl | hTailMem
            · exact hZero
            · exact hTailZero c hTailMem
        · refine Or.inr ⟨head :: before, chosen, suffix, ?_, ?_, hMatched, hFn,
            hArity, hFixed, ?_, ?_⟩
          · simp [hSplit]
          · intro c hc
            rcases List.mem_cons.mp hc with rfl | hMem
            · exact hZero
            · exact hBeforeZero c hMem
          · have hKeepChosen : names.contains chosen.function = true := by
              rw [hFn]
              exact kept
            rw [hSplit]
            simp only [← List.cons_append, List.filter_append, List.filter_cons,
              hKeepChosen, ↓reduceIte]
          · intro c hc
            have hMem : c ∈ head :: before := (List.mem_filter.mp hc).1
            rcases List.mem_cons.mp hMem with rfl | hBeforeMem
            · exact hZero
            · exact hBeforeZero c hBeforeMem
      · obtain ⟨hMatched, hFn, hArity, hFixed⟩ :=
          matched_details_of_ne_zero head runtimeRelated dispatchEq descriptorsEq
            mapped cellFound cellLive cellObjectEq hZero
        have hKeepHead : names.contains head.function = true := by
          rw [hFn]
          exact kept
        refine Or.inr ⟨[], head, tail, rfl, by simp, hMatched, hFn, hArity,
          hFixed, ?_, by simp⟩
        simp only [List.filter_cons, hKeepHead, ↓reduceIte, List.filter_nil,
          List.nil_append]

/--
Retaining every candidate whose target name belongs to a filter covering the
live semantic closure's function preserves the exact first-match lookup
`find? (fun c => c.matched != 0)`.
-/
theorem closureCandidates_find?_filter_eq_of_refines
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {closureId : FVarId}
    {closureIndex : Nat}
    {address : Word32}
    {witness : RefinementWitness}
    {runtime : RuntimeState}
    {location : Location}
    {cell : HeapCell}
    {function : Name}
    {arity : Nat}
    {captures : Array Value}
    {names : Array Name}
    (cs : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (runtimeRelated :
      ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq :
      witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure function arity captures)
    (kept : names.contains function = true) :
    cs.find? (fun c => c.matched != 0) =
      (cs.filter (fun c => names.contains c.function)).find?
        (fun c => c.matched != 0) := by
  rcases closureCandidates_filter_selection_of_refines cs runtimeRelated
      dispatchEq descriptorsEq mapped cellFound cellLive cellObjectEq kept with
    ⟨hAllZero, hFilterZero⟩ |
    ⟨before, chosen, suffix, hSplit, hBeforeZero, hMatched, _, _, _,
      hFilterSplit, hBeforeFilterZero⟩
  · have hLeft : cs.find? (fun c => c.matched != 0) = none := by
      apply List.find?_eq_none.mpr
      intro c hc
      simp [hAllZero c hc]
    have hRight :
        (cs.filter (fun c => names.contains c.function)).find?
          (fun c => c.matched != 0) = none := by
      apply List.find?_eq_none.mpr
      intro c hc
      simp [hFilterZero c hc]
    rw [hLeft, hRight]
  · have hChosen : (chosen.matched != 0) = true := by
      rw [hMatched]
      decide
    have hLeft : cs.find? (fun c => c.matched != 0) = some chosen := by
      rw [hSplit]
      exact list_find?_append_cons_of_prefix_false
        (fun c hc => by simp [hBeforeZero c hc]) hChosen
    have hRight :
        (cs.filter (fun c => names.contains c.function)).find?
          (fun c => c.matched != 0) = some chosen := by
      rw [hFilterSplit]
      exact list_find?_append_cons_of_prefix_false
        (fun c hc => by simp [hBeforeFilterZero c hc]) hChosen
    rw [hLeft, hRight]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
