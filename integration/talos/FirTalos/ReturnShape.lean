module

public import Batteries.Tactic.OpenPrivate
public import Fir.Compiler.Coverage
public import Fir.Wasm.Validate
import all Fir.Wasm.Validate

@[expose] public section

open Fir.Wasm
open private duplicatePassStep duplicateScan duplicatePass_absent_of_nodup from Fir.Wasm.Validate
open Fir.Wasm (firstDuplicateIndexed? hashSetOfArray validateModuleShapeWithIndex)

namespace Fir.Compiler.Coverage

open Fir.Wasm

private def returnTableModule (functions : Array Fir.Wasm.Function) : Fir.Wasm.Module := {
  imports := #[]
  functions := functions
  exports := functions.map (·.name)
  initializers := #[]
  runtimeOperations := #[]
}

private theorem firstDuplicateIndexed_none_of_nodup
    {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α]
    (values : Array α) (unique : values.toList.Nodup) :
    firstDuplicateIndexed? values = none := by
  let initial : Std.HashSet α := Std.HashSet.emptyWithCapacity values.size
  let duplicates := (values.toList.foldl duplicatePassStep (initial, initial)).2
  have passAbsent : ∀ query,
      (values.toList.foldl duplicatePassStep (initial, initial)).2.contains query = false :=
    duplicatePass_absent_of_nodup values.toList initial initial unique
      (by
        intro query member
        change (Std.HashSet.emptyWithCapacity values.size : Std.HashSet α).contains query = false
        simp only [Std.HashSet.contains_emptyWithCapacity])
      (by
        intro query
        change (Std.HashSet.emptyWithCapacity values.size : Std.HashSet α).contains query = false
        simp only [Std.HashSet.contains_emptyWithCapacity])
  have noMatch : ∀ query ∈ values.toList, duplicates.contains query = false := by
    intro query _
    exact passAbsent query
  simpa [duplicateScan, initial, duplicates, Array.foldl_toList,
    Array.find?_eq_none] using noMatch

private theorem hashSetOfArray_contains_of_mem
    {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (values : Array α) (item : α) (member : item ∈ values) :
    (hashSetOfArray values).contains item = true := by
  have memberList : item ∈ values.toList := by simpa using member
  unfold hashSetOfArray
  rw [← Array.foldl_toList]
  have containsAll : ∀ (items : List α) (initial : Std.HashSet α),
      ∀ item, item ∈ items →
        (items.foldl (fun set value => set.insert value) initial).contains item = true := by
    intro items
    induction items with
    | nil =>
        intro initial item member
        simp at member
    | cons head tail ih =>
        intro initial item member
        rcases List.mem_cons.mp member with same | member
        · subst item
          have preserve : ∀ (items : List α) (set : Std.HashSet α),
              set.contains head = true →
              (items.foldl (fun set value => set.insert value) set).contains head = true := by
            intro items
            induction items with
            | nil =>
                intro set present
                exact present
            | cons value rest ihPreserve =>
                intro set present
                simp only [List.foldl_cons]
                apply ihPreserve
                simp [present]
          rw [List.foldl_cons]
          apply preserve tail
          simp
        · apply ih (initial.insert head) item member
  exact containsAll values.toList (Std.HashSet.emptyWithCapacity values.size) item memberList

private theorem noneEmpty {α : Type} [BEq α] [Hashable α] :
    firstDuplicateIndexed? (#[] : Array α) = none := by rfl

private theorem successfulExports {α : Type} (xs : Array α)
    (step : α → PUnit → Except SymbolicError (ForInStep PUnit))
    (all : ∀ x ∈ xs, step x () = .ok (.yield ())) :
    forIn xs () step = .ok () := by
  rw [← Array.forIn_toList]
  have b : ∀ x ∈ xs.toList, step x () = .ok (.yield ()) := by simpa using all
  generalize xs.toList = items at b ⊢
  induction items with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.forIn_cons, b _ (by simp)]
    exact ih fun x h => b x (List.mem_cons_of_mem _ h)

private theorem returnTable_shape
    (functions : Array Fir.Wasm.Function)
    (unique : (functions.toList.map (·.name)).Nodup)
    (noCalls : Fir.Wasm.collectRuntimeOps functions = #[]) :
    validateModuleShapeWithIndex (returnTableModule functions).checkIndex
      (returnTableModule functions) = .ok () := by
  let module := returnTableModule functions
  have namesUnique : (functions.map (·.name)).toList.Nodup := by
    simpa using unique
  have noFunctionDuplicate : firstDuplicateIndexed? (functions.map (·.name)) = none :=
    firstDuplicateIndexed_none_of_nodup _ namesUnique
  have noExportDuplicate : firstDuplicateIndexed? module.exports = none := by
    simpa [module, returnTableModule] using noFunctionDuplicate
  have allExportsKnown : ∀ name ∈ module.exports,
      (hashSetOfArray (module.functions.map (·.name))).contains name = true := by
    intro name member
    have memberFunctions : name ∈ module.functions.map (·.name) := by
      simpa [module, returnTableModule] using member
    exact hashSetOfArray_contains_of_mem _ name memberFunctions
  change validateModuleShapeWithIndex module.checkIndex module = .ok ()
  unfold validateModuleShapeWithIndex
  simp only [module, returnTableModule, noFunctionDuplicate, noCalls,
    Array.map_empty, Array.filterMap_empty, Array.empty_append, bind, Except.bind, pure,
    Except.pure, noneEmpty, ← Array.forIn_toList, Array.toList_empty, List.forIn_nil,
    Array.mapIdx_empty, List.zipIdx_nil, Option.isSome_none, Bool.false_eq_true, ite_false]
  rw [Array.forIn_toList, successfulExports]
  · rfl
  intro n h
  erw [allExportsKnown n h]
  rfl

open private validateFunctionWithIndex from Fir.Wasm.Validate
open Fir.Wasm (validateLazyCacheInitializers)

/-- A closed table with unique names, no runtime operations and
context-independent row checks passes the production module validator. -/
theorem validateReturnTable (functions : Array Fir.Wasm.Function)
    (unique : (functions.toList.map (·.name)).Nodup)
    (noCalls : collectRuntimeOps functions = #[])
    (rows : ∀ f ∈ functions, ∀ m, validateFunction m f = .ok ()) :
    validateModule {
      imports := #[], functions, exports := functions.map (·.name),
      initializers := #[], runtimeOperations := #[] } = .ok () := by
  let m := returnTableModule functions
  have all : ∀ fs : List Fir.Wasm.Function, (∀ f ∈ fs, f ∈ functions) →
      ForM.forM fs (validateFunctionWithIndex m.checkIndex m) = .ok () := by
    intro fs
    induction fs with
    | nil => intro; rfl
    | cons f tail ih =>
      intro included
      rw [List.forM_cons]
      have valid : validateFunctionWithIndex m.checkIndex m f = .ok () :=
        rows f (included f (by simp)) m
      rw [valid]
      exact ih fun g h => included g (List.mem_cons_of_mem _ h)
  change validateModule (returnTableModule functions) = .ok ()
  unfold validateModule
  simp only [returnTable_shape functions unique noCalls, bind, Except.bind]
  have cache : validateLazyCacheInitializers (returnTableModule functions) = .ok () := by
    unfold validateLazyCacheInitializers
    have v : (returnTableModule functions).lazyCacheInitializersValid = true := by
      simp [returnTableModule, Fir.Wasm.Module.lazyCacheInitializersValid, listAllUnique]
    rw [v]
    rfl
  rw [cache]
  change functions.forM (validateFunctionWithIndex m.checkIndex m) = .ok ()
  have checked := all functions.toList (fun _ h => Array.mem_toList_iff.mp h)
  rw [← Array.toArray_toList (xs := functions)]
  simp only [Array.forM_eq_forM]
  rw [List.forM_toArray]
  exact checked

end Fir.Compiler.Coverage
