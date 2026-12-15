import FirBlueprint.Targets.PapPathHit
import FirBlueprint.Targets.PapPathSelection

open Lean
open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

/--
Executable count of candidate tests performed by linear closure dispatch:
counts tests up to and including the first candidate with `c.matched != 0`, or
`cs.length` if every candidate has `c.matched = 0`.
-/
def testedCount
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {closureId : FVarId}
    {closureIndex : Nat}
    {address : Word32} :
    List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address) → Nat
  | [] => 0
  | c :: cs =>
      if c.matched != 0 then
        1
      else
        testedCount cs + 1

private theorem list_take_append_cons_length_succ
    {α : Type} (before suffix : List α) (chosen : α) :
    (before ++ chosen :: suffix).take (before.length + 1) =
      before ++ [chosen] := by
  induction before with
  | nil =>
      simp
  | cons head tail ih =>
      simp [ih]

/--
Exact test count when a nonmatching prefix `before` precedes a matching
candidate `chosen`.
-/
theorem testedCount_append_cons_of_prefix_zero
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {closureId : FVarId}
    {closureIndex : Nat}
    {address : Word32}
    (before : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (chosen :
      ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address)
    (suffix : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (hBefore : ∀ c ∈ before, c.matched = 0)
    (hChosen : (chosen.matched != 0) = true) :
    testedCount (before ++ chosen :: suffix) = before.length + 1 := by
  induction before with
  | nil =>
      simp only [List.nil_append, testedCount, hChosen, ↓reduceIte,
        List.length_nil, Nat.zero_add]
  | cons head tail ih =>
      have hHeadZero : head.matched = 0 := hBefore head List.mem_cons_self
      have hHeadFalse : (head.matched != 0) = false := by
        simp [hHeadZero]
      simp only [List.cons_append, testedCount, hHeadFalse, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      rw [ih (fun c hc => hBefore c (List.mem_cons_of_mem head hc))]

/--
Exact test count when every candidate in `cs` has `c.matched = 0`.
-/
theorem testedCount_eq_length_of_all_zero
    {sourceModule : Fir.Wasm.Module}
    {sourceFunction : Fir.Wasm.Function}
    {labels : LabelContext}
    {module : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {closureId : FVarId}
    {closureIndex : Nat}
    {address : Word32}
    (cs : List
      (ClosureCandidateCase sourceModule sourceFunction labels module spec
        initial closureId closureIndex address))
    (hZero : ∀ c ∈ cs, c.matched = 0) :
    testedCount cs = cs.length := by
  induction cs with
  | nil =>
      rfl
  | cons head tail ih =>
      have hHeadZero : head.matched = 0 := hZero head List.mem_cons_self
      have hHeadFalse : (head.matched != 0) = false := by
        simp [hHeadZero]
      simp only [testedCount, hHeadFalse, Bool.false_eq_true, ↓reduceIte,
        List.length_cons]
      rw [ih (fun c hc => hZero c (List.mem_cons_of_mem head hc))]

/--
Filtering a list of resolved closure candidates by any target-name array that
retains the live semantic closure's function decomposes the full linear-dispatch
test count into the filtered test count plus the number of dropped candidates
within the tested prefix, in both the matching and all-miss cases and without
assuming declaration-name uniqueness.
-/
theorem closureCandidates_testedCount_eq_filter_add_dropped_of_refines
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
    testedCount cs =
      testedCount (cs.filter (fun c => names.contains c.function)) +
        ((cs.take (testedCount cs)).filter
          (fun c => !names.contains c.function)).length := by
  rcases closureCandidates_filter_selection_of_refines cs runtimeRelated
      dispatchEq descriptorsEq mapped cellFound cellLive cellObjectEq kept with
    ⟨hAllZero, hFilterZero⟩ |
    ⟨before, chosen, suffix, hSplit, hBeforeZero, hMatched, hFn, _, _,
      hFilterSplit, hBeforeFilterZero⟩
  · have hFull : testedCount cs = cs.length :=
      testedCount_eq_length_of_all_zero cs hAllZero
    have hFiltered :
        testedCount (cs.filter (fun c => names.contains c.function)) =
          (cs.filter (fun c => names.contains c.function)).length :=
      testedCount_eq_length_of_all_zero _ hFilterZero
    rw [hFull, hFiltered, List.take_length]
    exact list_length_eq_filter_add_filter_not cs (fun c => names.contains c.function)
  · have hChosen : (chosen.matched != 0) = true := by
      rw [hMatched]
      decide
    have hFull : testedCount cs = before.length + 1 := by
      rw [hSplit]
      exact testedCount_append_cons_of_prefix_zero before chosen suffix
        hBeforeZero hChosen
    have hFiltered :
        testedCount (cs.filter (fun c => names.contains c.function)) =
          (before.filter (fun c => names.contains c.function)).length + 1 := by
      rw [hFilterSplit]
      exact testedCount_append_cons_of_prefix_zero
        (before.filter (fun c => names.contains c.function)) chosen
        (suffix.filter (fun c => names.contains c.function))
        hBeforeFilterZero hChosen
    have hKeepChosen : names.contains chosen.function = true := by
      rw [hFn]
      exact kept
    have hTake : cs.take (testedCount cs) = before ++ [chosen] := by
      rw [hFull, hSplit]
      exact list_take_append_cons_length_succ before suffix chosen
    have hDropped :
        ((cs.take (testedCount cs)).filter
            (fun c => !names.contains c.function)).length =
          (before.filter (fun c => !names.contains c.function)).length := by
      rw [hTake]
      simp only [List.filter_append, List.filter_cons, hKeepChosen,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil]
    have hPartition :=
      list_length_eq_filter_add_filter_not before (fun c => names.contains c.function)
    rw [hDropped, hFull, hFiltered]
    omega


end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
