module

public import FirTalos.Binary.RoutedOperationSet
import all Fir.Wasm.Emit.CachedExport
import all FirTalos.ExportRoutingRefinementRoute

/-!
# A successful route exposes its cache guard

If a requested name is an initializer with an internal function row, a
successful cache route must have found the row's singleton result and its
registered cache-set operation. Earlier route steps preserve initializer
names, operation metadata, and the signatures of existing rows.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.RoutedOps

open Lean (Name)
open Fir.Wasm Fir.Wasm.Emit Fir.Wasm.Emit.CachedExport
open private functionShape from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (functionShapeAt)
open Fir.Wasm.Emit.CachedExport (routeOne)
open private one_internal from FirTalos.ExportRoutingRefinementRoute

private theorem listRoute_preserves_initializers {names : List Name}
    {m out : Fir.Wasm.Module}
    (ok : names.foldlM routeOne m = .ok out) : out.initializers = m.initializers := by
  induction names generalizing m with
  | nil => cases ok; rfl
  | cons name names ih =>
      rw [List.foldlM_cons] at ok
      cases first : routeOne m name with
      | error error => rw [first] at ok; cases ok
      | ok mid =>
          rw [first] at ok
          exact (ih ok).trans (routeOne_preserves_initializers m name mid first)

private theorem listRoute_split {names : List Name}
    {m out : Fir.Wasm.Module} {name : Name}
    (ok : names.foldlM routeOne m = .ok out) (member : name ∈ names) :
    ∃ pre suffix mid next,
      names = pre ++ name :: suffix ∧
      pre.foldlM routeOne m = .ok mid ∧
      routeOne mid name = .ok next ∧
      suffix.foldlM routeOne next = .ok out := by
  obtain ⟨pre, suffix, namesEq, _⟩ := List.eq_append_cons_of_mem member
  subst names
  rw [List.foldlM_append] at ok
  cases preResult : pre.foldlM routeOne m with
  | error error => rw [preResult] at ok; cases ok
  | ok mid =>
      rw [preResult] at ok
      simp only [Bind.bind, Except.bind] at ok
      rw [List.foldlM_cons] at ok
      cases stepResult : routeOne mid name with
      | error error => rw [stepResult] at ok; cases ok
      | ok next =>
          simp only [stepResult, Bind.bind, Except.bind] at ok
          exact ⟨pre, suffix, mid, next, rfl, preResult, stepResult, ok⟩

private theorem preRoute_preserves_shape {pre : List Name}
    {m mid : Fir.Wasm.Module} {index : Nat}
    (ok : pre.foldlM routeOne m = .ok mid)
    (below : index < m.functions.size) :
    functionShapeAt mid.functions index = functionShapeAt m.functions index := by
  have routed : CachedExport.route m pre.toArray = .ok mid := by
    unfold CachedExport.route
    rw [← Array.foldlM_toList]
    simpa using ok
  exact CachedExport.route_preserves_functionShape m pre.toArray index mid routed below

theorem guard_of_route {m out : Fir.Wasm.Module} {entries : Array Name}
    {name : Name} {i : Nat} {f : Fir.Wasm.Function}
    (ok : CachedExport.route m entries = .ok out)
    (mem : name ∈ entries)
    (init : name ∈ m.initializers)
    (found : m.functions.findIdx? (·.name == name) = some i)
    (row : m.functions[i]? = some f) :
    ∃ k, f.results = #[k] ∧ RuntimeOp.cacheSet name k ∈ m.runtimeOperations := by
  have listOk : entries.toList.foldlM routeOne m = .ok out := by
    change entries.foldlM routeOne m = .ok out at ok
    rw [← Array.foldlM_toList] at ok
    exact ok
  obtain ⟨pre, suffix, mid, next, split, preOk, stepOk, _suffixOk⟩ :=
    listRoute_split listOk (Array.mem_toList_iff.mpr mem)
  have initsEq : mid.initializers = m.initializers :=
    listRoute_preserves_initializers preOk
  have midInit : name ∈ mid.initializers := by rw [initsEq]; exact init
  have runtimeEq : mid.runtimeOperations = m.runtimeOperations := by
    have routed : CachedExport.route m pre.toArray = .ok mid := by
      unfold CachedExport.route
      rw [← Array.foldlM_toList]
      simpa using preOk
    exact RoutedOps.route_runtimeOperations routed
  have below : i < m.functions.size := (Array.getElem?_eq_some_iff.mp row).1
  have shape := preRoute_preserves_shape preOk below
  have beforeAtShape : functionShapeAt mid.functions i = some (functionShape f) := by
    simpa [functionShapeAt, row] using shape
  cases midAt : mid.functions[i]? with
  | none => simp [functionShapeAt, midAt] at beforeAtShape
  | some g =>
      have sameShape : functionShape g = functionShape f := by
        simpa [functionShapeAt, midAt] using beforeAtShape
      have gResults : g.results = f.results := by
        simpa [functionShape] using congrArg (fun shape => shape.2.2) sameShape
      have midBelow : i < mid.functions.size := (Array.getElem?_eq_some_iff.mp midAt).1
      have midBang : mid.functions[i]! = g := by
        simp [getElem!_def, midAt]
      have midOrdinary : mid.functions[i] = g :=
        Option.some.inj ((Array.getElem?_eq_some_getElem mid.functions i midBelow).symm.trans midAt)
      have sourceOrdinary : m.functions[i] = f :=
        Option.some.inj ((Array.getElem?_eq_some_getElem m.functions i below).symm.trans row)
      have midFound : mid.functions.findIdx? (·.name == name) = some i := by
        obtain ⟨_, atName, earlier⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
        apply Array.findIdx?_eq_some_iff_getElem.mpr
        refine ⟨midBelow, ?_, ?_⟩
        · have gName : g.name = f.name := congrArg Prod.fst sameShape
          rw [sourceOrdinary] at atName
          rw [midOrdinary, gName]
          exact atName
        · intro j jBelow
          have sourceBelow : j < m.functions.size := Nat.lt_trans jBelow below
          have sourceAt := preRoute_preserves_shape preOk sourceBelow
          have midAtShape : functionShapeAt mid.functions j =
              functionShapeAt m.functions j := sourceAt
          have sameName : mid.functions[j].name = m.functions[j].name := by
            unfold functionShapeAt at midAtShape
            have sourceJAt := Array.getElem?_eq_some_getElem m.functions j sourceBelow
            cases midJAt : mid.functions[j]? with
            | none => rw [midJAt, sourceJAt] at midAtShape; simp at midAtShape
            | some hfn =>
                have midJBelow : j < mid.functions.size := (Array.getElem?_eq_some_iff.mp midJAt).1
                have midJOrdinary : mid.functions[j] = hfn :=
                  Option.some.inj ((Array.getElem?_eq_some_getElem mid.functions j midJBelow).symm.trans midJAt)
                rw [midJAt, sourceJAt] at midAtShape
                simp only [Option.map_some] at midAtShape
                have shapeEq : functionShape hfn = functionShape m.functions[j] :=
                  Option.some.inj midAtShape
                simpa [functionShape, midJOrdinary] using congrArg Prod.fst shapeEq
          rw [sameName]
          exact earlier j jBelow
      cases initFound : mid.initializers.findIdx? (· == name) with
      | none =>
          have absent := (Array.findIdx?_eq_none_iff.mp initFound) name midInit
          simp at absent
      | some slot =>
          obtain ⟨kind, resultShape, operation, _⟩ := one_internal initFound midFound stepOk
          refine ⟨kind, ?_, ?_⟩
          · rw [midBang] at resultShape
            exact gResults.symm.trans resultShape
          · simpa [runtimeEq] using operation

end FirTalos.RoutedOps
