import FirBlueprint.Targets.PapPathRows
import FirBlueprint.Targets.PapResumeConcrete
import FirBlueprint.Targets.PapResumeRank

open Lean
open Lean.Compiler
open Fir.Wasm
open Fir.Wasm.Concrete
open Fir.LeanIR.Impure
open FirTalos
open FirTalos.Concrete
open FirTalos.Correctness

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets

private theorem closureCandidate_matched_ne_zero_eq_matchesClosureRow
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {labels : LabelContext}
    {m : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {cid : FVarId}
    {idx : Nat}
    {address : Word32}
    {witness : RefinementWitness}
    {runtime : RuntimeState}
    {location : Location}
    {cell : HeapCell}
    {fn : Name}
    {arity : Nat}
    {caps : Array Value}
    (c : ClosureCandidateCase sm sf labels m spec initial cid idx address)
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure fn arity caps) :
    (c.matched != 0) = matchesClosureRow fn arity caps.size c.source := by
  have hMatched :=
    c.matched_eq_of_refines runtimeRelated dispatchEq descriptorsEq mapped
      cellFound cellLive cellObjectEq
  have hRow :
      matchesClosureRow fn arity caps.size c.source =
        (c.function == fn && c.arity == arity && c.fixed == caps.size) := by
    unfold matchesClosureRow
    rw [c.sourceMatcher]
  rw [hRow]
  cases hCond : (fn == c.function && arity == c.arity && caps.size == c.fixed) with
  | true =>
      simp only [hCond, ↓reduceIte] at hMatched
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨⟨hFn, hArity⟩, hFixed⟩
      rw [hMatched, hFn, hArity, hFixed]
      simp only [beq_self_eq_true, Bool.and_self]
      decide
  | false =>
      simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hMatched
      have hSymFalse :
          (c.function == fn && c.arity == arity && c.fixed == caps.size) = false := by
        apply Bool.eq_false_iff.mpr
        intro hTrue
        simp only [Bool.and_eq_true, beq_iff_eq] at hTrue
        rcases hTrue with ⟨⟨hFn, hArity⟩, hFixed⟩
        simp only [hFn, hArity, hFixed, beq_self_eq_true, Bool.and_self,
          Bool.true_eq_false] at hCond
      rw [hMatched, hSymFalse]
      decide

private theorem keepRow_closureCandidate_source
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {labels : LabelContext}
    {m : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {cid : FVarId}
    {idx : Nat}
    {address : Word32}
    (names : Array Name)
    (c : ClosureCandidateCase sm sf labels m spec initial cid idx address) :
    keepRow names c.source = names.contains c.function := by
  unfold keepRow
  rw [c.sourceMatcher]

/-- For an arbitrary executable closure-candidate list at a related live closure
heap cell, `testedCount cs` is determined directly by the projected source rows
`cs.map (·.source)` and the `matchesClosureRow` row-identity predicate. -/
theorem closureCandidates_testedCount_eq_min_findIdx_matchesClosureRow
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {labels : LabelContext}
    {m : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {cid : FVarId}
    {idx : Nat}
    {address : Word32}
    {witness : RefinementWitness}
    {runtime : RuntimeState}
    {location : Location}
    {cell : HeapCell}
    {fn : Name}
    {arity : Nat}
    {caps : Array Value}
    (cs : List (ClosureCandidateCase sm sf labels m spec initial cid idx address))
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure fn arity caps) :
    testedCount cs =
      min cs.length (((cs.map (·.source)).findIdx (matchesClosureRow fn arity caps.size)) + 1) := by
  induction cs with
  | nil =>
      simp [testedCount]
  | cons head tail ih =>
      have hHead :=
        closureCandidate_matched_ne_zero_eq_matchesClosureRow head runtimeRelated
          dispatchEq descriptorsEq mapped cellFound cellLive cellObjectEq
      cases hMatch : matchesClosureRow fn arity caps.size head.source with
      | true =>
          have hHeadTrue : (head.matched != 0) = true := hHead.trans hMatch
          simp only [testedCount, hHeadTrue, ↓reduceIte, List.map_cons,
            List.findIdx_cons, hMatch, List.length_cons]
          omega
      | false =>
          have hHeadFalse : (head.matched != 0) = false := hHead.trans hMatch
          simp only [testedCount, hHeadFalse, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.findIdx_cons, hMatch, List.length_cons]
          rw [ih]
          omega

/-- Filtering executable closure candidates by declaration-name membership in
`names` commutes with projecting to source rows `(·.source)` via `keepRow names`,
preserving exact order and multiplicity without assuming uniqueness. -/
theorem closureCandidates_filter_map_source
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {labels : LabelContext}
    {m : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {cid : FVarId}
    {idx : Nat}
    {address : Word32}
    (names : Array Name)
    (cs : List (ClosureCandidateCase sm sf labels m spec initial cid idx address)) :
    (cs.filter (fun c => names.contains c.function)).map (·.source) =
      (cs.map (·.source)).filter (keepRow names) := by
  induction cs with
  | nil =>
      rfl
  | cons head tail ih =>
      have hKeep := keepRow_closureCandidate_source names head
      cases hMem : names.contains head.function with
      | true =>
          simp only [List.filter_cons, List.map_cons, hKeep, hMem, ↓reduceIte, ih]
      | false =>
          simp only [List.filter_cons, List.map_cons, hKeep, hMem,
            Bool.false_eq_true, ↓reduceIte, ih]

/-- Analogous projected-row formula for `testedCount` after filtering executable
closure candidates by name membership in `names`, expressed directly in terms of
`(cs.map (·.source)).filter (keepRow names)` without any uniqueness assumption. -/
theorem closureCandidates_filter_testedCount_eq_min_findIdx_matchesClosureRow
    {sm : Fir.Wasm.Module}
    {sf : Fir.Wasm.Function}
    {labels : LabelContext}
    {m : Wasm.Module}
    {spec : Wasm.HostSpec Host}
    {initial : Wasm.Store Host}
    {cid : FVarId}
    {idx : Nat}
    {address : Word32}
    {witness : RefinementWitness}
    {runtime : RuntimeState}
    {location : Location}
    {cell : HeapCell}
    {fn : Name}
    {arity : Nat}
    {caps : Array Value}
    (names : Array Name)
    (cs : List (ClosureCandidateCase sm sf labels m spec initial cid idx address))
    (runtimeRelated : ConcreteRuntimeRel initial.host.runtime witness runtime)
    (dispatchEq : witness.closureDispatch = initial.host.closureDispatch)
    (descriptorsEq : witness.closureDescriptors = initial.host.closureDescriptors)
    (mapped : witness.locations.lookup? location = some address)
    (cellFound : findCell? runtime.heap location = some cell)
    (cellLive : cell.live = true)
    (cellObjectEq : cell.object = .closure fn arity caps) :
    testedCount (cs.filter (fun c => names.contains c.function)) =
      min ((cs.map (·.source)).filter (keepRow names)).length
        ((((cs.map (·.source)).filter (keepRow names)).findIdx
          (matchesClosureRow fn arity caps.size)) + 1) := by
  have hBase :=
    closureCandidates_testedCount_eq_min_findIdx_matchesClosureRow
      (cs.filter (fun c => names.contains c.function))
      runtimeRelated dispatchEq descriptorsEq mapped cellFound cellLive cellObjectEq
  have hProj := closureCandidates_filter_map_source names cs
  have hLen :
      (cs.filter (fun c => names.contains c.function)).length =
        ((cs.map (·.source)).filter (keepRow names)).length := by
    rw [← hProj, List.length_map]
  rw [hBase, hProj, hLen]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension.PapTargets
