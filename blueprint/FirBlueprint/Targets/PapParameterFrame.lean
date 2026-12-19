import FirBlueprint.Targets.NamedAlias
import FirBlueprint.Targets.PapResumeIndex
import FirBlueprint.Targets.PapResumeCall

open Lean Lean.Compiler Fir.Wasm Fir.Wasm.Concrete Fir.LeanIR.Impure
open FirTalos FirTalos.Concrete FirTalos.Correctness
namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

open private findFVar?_append_eq_some_of_getElem? from FirTalos.ConcreteReuseCapacityCacheCorrectness

variable {ps : Array (LCNF.Param .impure)} {args : Array Value} {callee : Env}
  {sf : Fir.Wasm.Function} {fn : Wasm.Function} {physical : List Wasm.Value}
  {ks : Array AbiKind} {w : RefinementWitness}

theorem distinct_parameter_names (distinct : (ps.map (·.fvarId)).toList.Nodup) :
    (ps.toList.map (·.fvarId.name)).Nodup := by
  rw [Array.toList_map] at distinct
  simpa only [List.map_map, Function.comp_def] using
    distinct.map (f := FVarId.name) (fun _ _ eq => congrArg FVarId.mk eq)

/-- A parameter keeps its positional index in the presence of later locals. -/
theorem parameterIndex {i : Nat}
    (distinct : (ps.map (·.fvarId)).toList.Nodup)
    (names : sf.params.toList.map Prod.fst = ps.toList.map (·.fvarId))
    (hi : i < ps.size) :
    findFVar? (functionBindings sf) ps[i].fvarId = some i := by
  have ids : (sf.params.toList.map (·.fst.name)).Nodup := by
    have eq := congrArg (List.map FVarId.name) names
    simp only [List.map_map, Function.comp_def] at eq
    rw [eq]
    exact distinct_parameter_names distinct
  have indexed : (sf.params.toList.map Prod.fst)[i]? = some ps[i].fvarId := by
    rw [names, List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hi]
    rfl
  rw [List.getElem?_map] at indexed
  obtain ⟨v, hit, eq⟩ := Option.map_eq_some_iff.mp indexed
  exact findFVar?_append_eq_some_of_getElem? ids hit (congrArg FVarId.name eq)

/-- Zipping the compiler's parameter kinds preserves the source names in order. -/
theorem parameterNames
    (bindings : sf.params.toList = (ps.toList.zip ks.toList).map fun p => (p.1.fvarId, p.2))
    (size : ps.toList.length = ks.toList.length) :
    sf.params.toList.map Prod.fst = ps.toList.map (·.fvarId) := by
  rw [bindings, List.map_map]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map fun p : LCNF.Param .impure => p.fvarId) (List.map_fst_zip size.le)

/-- The same row initializes the source environment and the adapted
function's locals. This relates every lookup, including erased parameters. -/
theorem envOfParams
    (distinct : (ps.map (·.fvarId)).toList.Nodup)
    (bindings : sf.params.toList = (ps.toList.zip ks.toList).map fun p => (p.1.fvarId, p.2))
    (bound : bindParams ps args = .ok callee)
    (row : ConstructorArgumentsRelated w ks.toList physical args.toList) :
    FirTalos.Concrete.EnvLocalsRelated w (functionBindings sf) callee (fn.toLocals physical) := by
  have size : ps.toList.length = ks.toList.length := by
    simpa [NamedEntry.bindParams_size_eq bound] using row.semanticLength
  have names := parameterNames bindings size
  intro x value hit
  obtain ⟨p, mem, same⟩ := (lookup_bindParams_iff bound).mp ⟨value, hit⟩
  have eq : p.fvarId = x := congrArg FVarId.mk same
  subst x
  obtain ⟨i, hp⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at hp
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp hp
  rw [NamedEntry.lookup_bindParams_getElem distinct bound i hi] at hit
  cases hit
  have hj : i < args.size := by rwa [NamedEntry.bindParams_size_eq bound]
  obtain ⟨k, v, hk, hv, val⟩ := row.resolveAt
    (index := i) (by rw [Array.getElem?_toList, Array.getElem?_eq_getElem hj])
  have entry : sf.params.toList[i]? = some (ps[i].fvarId, k) := by
    rw [bindings, List.getElem?_map, List.zip_eq_zipWith, List.getElem?_zipWith, hk,
      Array.getElem?_toList, Array.getElem?_eq_getElem hi]
    rfl
  refine ⟨i, k, v, parameterIndex distinct names hi, ?_, PapTargets.read_param hv, val⟩
  rw [functionBindings, List.getElem?_append_left (List.getElem?_eq_some_iff.mp entry).choose, entry]
  rfl

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
