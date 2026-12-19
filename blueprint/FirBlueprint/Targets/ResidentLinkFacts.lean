import Fir.Wasm.Emit.ResidentLinker
import Batteries.Tactic.OpenPrivate

/-! Shared proofs about the resident linker. The call graph retains the
declaration order and only the names needed by the reachability check.
The validation rule accepts an arbitrary module and a proof for each row. -/

set_option autoImplicit false

namespace FirBlueprint.Targets.ResidentLinkFacts

open Lean Fir.Wasm Fir.Wasm.Emit
open private applySteps applyStep from Fir.Wasm.Emit.ResidentLinker
open private functionCalls instructionCalls reachableNames from Fir.Wasm.Emit.ResidentDeadCode
open private validateLazyCacheInitializers from Fir.Wasm.Validate

theorem forIn_ok_of_yield {α ε : Type} (xs : Array α)
    (f : α → PUnit → Except ε (ForInStep PUnit))
    (ok : ∀ a ∈ xs, f a () = .ok (.yield ())) :
    forIn xs () f = .ok () := by
  rw [← Array.forIn_toList]
  have listOk (l : List α) (h : ∀ a ∈ l, f a () = .ok (.yield ())) :
      forIn l () f = .ok () := by
    induction l with
    | nil => rfl
    | cons a rest ih =>
      rw [List.forIn_cons, h a (List.mem_cons_self ..)]
      exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)
  exact listOk xs.toList fun a h => ok a (Array.mem_toList_iff.mp h)

private theorem mapM_ok_of_pointwise {α β ε : Type} (f : α → Except ε β)
    (g : α → β) (xs : List α) (h : ∀ a ∈ xs, f a = .ok (g a)) :
    xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp [List.mapM_cons, h a (by simp), ih (fun b hb => h b (by simp [hb])),
      Bind.bind, Except.bind, pure, Except.pure]

theorem arrayMapM_ok_of_pointwise {α β ε : Type} (f : α → Except ε β)
    (g : α → β) (xs : Array α) (h : ∀ a ∈ xs, f a = .ok (g a)) :
    xs.mapM f = .ok (xs.map g) := by
  rw [Array.mapM_eq_mapM_toList, mapM_ok_of_pointwise f g xs.toList
    (fun a ha => h a (Array.mem_toList_iff.mp ha))]
  rw [← Array.toList_map]
  rfl

theorem applySteps_append (first rest : List ResidentLinker.Step) (m : Fir.Wasm.Module) :
    applySteps false (first ++ rest) m =
      (applySteps false first m >>= applySteps false rest) := by
  induction first generalizing m with
  | nil => rfl
  | cons step steps ih =>
    simp only [List.cons_append, applySteps]
    cases applyStep false step m with
    | error err => rfl
    | ok m' => exact ih m'

open private RefinementState RefinementState.function refineFunctionLocalsOnce from Fir.Wasm.Emit.ResidentCallSite

private theorem emptyRefineOnce (s : RefinementState) :
    RefinementState.function (refineFunctionLocalsOnce #[] s) = RefinementState.function s := by
  simp only [refineFunctionLocalsOnce, Array.filterMap_empty, Array.getElem?_empty,
    Array.map_id']

private theorem emptyRefineLoop (fuel : Nat) (s : RefinementState) :
    RefinementState.function (ResidentCallSite.refineFunctionLocals.loop #[] fuel s) = RefinementState.function s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [ResidentCallSite.refineFunctionLocals.loop.eq_def]
    dsimp only
    split
    · exact emptyRefineOnce s
    · exact (ih _).trans (emptyRefineOnce s)

theorem emptyRefine (f : Function) :
    ResidentCallSite.refineFunctionLocals #[] f = f := by
  unfold ResidentCallSite.refineFunctionLocals
  exact emptyRefineLoop _ _

private theorem fold_append (xs : List Instruction)
    (ih : ∀ i ∈ xs, ∀ p q : List Name, instructionCalls (p ++ q) i = instructionCalls p i ++ q)
    (p q : List Name) :
    xs.foldl instructionCalls (p ++ q) = xs.foldl instructionCalls p ++ q := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs tail =>
    simp only [List.foldl_cons, ih i (List.mem_cons_self ..), tail (fun j hj => ih j (List.mem_cons_of_mem _ hj)) _]

private theorem instr_append (i : Instruction) (p q : List Name) :
    instructionCalls (p ++ q) i = instructionCalls p i ++ q := by
  cases i with
  | block _ xs | loop _ xs =>
    simp only [instructionCalls]
    exact fold_append xs (fun j _ a b => instr_append j a b) _ _
  | ifElse xs ys =>
    simp only [instructionCalls, fold_append xs (fun j _ a b => instr_append j a b),
      fold_append ys (fun j _ a b => instr_append j a b)]
  | call target => cases target <;> simp [instructionCalls]
  | _ => simp [instructionCalls]
termination_by sizeOf i
decreasing_by all_goals (have := List.sizeOf_lt_of_mem ‹_›; simp_wf; omega)

def recollect (m : Fir.Wasm.Module) : Fir.Wasm.Module :=
  let ops := collectRuntimeOps m.functions
  { m with imports := ops.mapIdx Fir.Wasm.runtimeImport, runtimeOperations := ops }

open private remapInstruction remapGlobalIndex remapFunction from Fir.Wasm.Emit.ResidentDeadCode

private theorem remapInstruction_empty (indices : Std.HashMap Name Nat) (i : Instruction) :
    remapInstruction #[] indices 0 0 i = .ok i := by
  fun_induction remapInstruction (#[] : Array Name) indices 0 0 i <;>
    try simp only [remapGlobalIndex, Nat.not_lt_zero, ↓reduceIte,
      Nat.zero_add, Nat.sub_zero, Bind.bind, Except.bind]
  all_goals
    first
    | rfl
    | (repeat' rw [mapM_ok_of_pointwise _ id _ ‹_›]
       simp only [List.map_id, pure, Except.pure])

private theorem remapFunction_empty (indices : Std.HashMap Name Nat) (f : Function) :
    remapFunction #[] indices 0 0 f = .ok f := by
  simp only [remapFunction, mapM_ok_of_pointwise _ id _ (fun i _ =>
    remapInstruction_empty indices i), List.map_id, Bind.bind, Except.bind, pure, Except.pure]

@[local cbv_eval] private theorem remapFunctions_empty (indices : Std.HashMap Name Nat)
    (functions : Array Function) :
    (functions.mapM (remapFunction #[] indices 0 0)) = .ok functions := by
  simp only [arrayMapM_ok_of_pointwise _ id _ (fun i _ =>
    remapFunction_empty indices i), Array.map_id]

abbrev Graph := List (Name × List Name)

/-- Replay the linker traversal on a list of names so proof reduction can omit function bodies. -/
def explore (graph : Graph) : Nat → List Name → List Name → Option (List Name)
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | fuel + 1, n :: rest, seen =>
    if seen.contains n then explore graph fuel rest seen
    else do explore graph fuel ((← graph.lookup n) ++ rest) (n :: seen)

private theorem moreCalls (f : Function) (pending : List Name) :
    functionCalls f pending = functionCalls f [] ++ pending := by
  simpa only [functionCalls, List.nil_append] using fold_append f.body (fun j _ => instr_append j) [] pending

theorem explore_correct (graph : Graph) (fuel : Nat) (pending seen finalSeen : List Name)
    (functions : Std.HashMap Name Function) (imports visited : Std.HashSet Name)
    (visitedEq : ∀ n, visited.contains n = seen.contains n)
    (lookup : ∀ n, seen.contains n = false →
      (functions[n]?).map (fun f => functionCalls f []) = graph.lookup n)
    (ok : explore graph fuel pending seen = some finalSeen) :
    ∃ finalSet, reachableNames functions imports pending visited = .ok finalSet ∧
      ∀ n, finalSet.contains n = finalSeen.contains n := by
  induction fuel generalizing pending seen functions visited with
  | zero =>
    cases pending with
    | nil =>
      cases ok
      exact ⟨_, by rw [reachableNames.eq_def]; rfl, visitedEq⟩
    | cons => contradiction
  | succ fuel ih =>
    cases pending with
    | nil =>
      cases ok
      exact ⟨_, by rw [reachableNames.eq_def]; rfl, visitedEq⟩
    | cons n rest =>
      rw [explore] at ok
      rw [reachableNames.eq_def]
      dsimp only
      rw [visitedEq]
      split at ok
      next already =>
        simp only [already, ↓reduceIte]
        exact ih rest seen functions visited visitedEq lookup ok
      next fresh =>
        have fresh' : seen.contains n = false := Bool.eq_false_iff.mpr fresh
        simp only [fresh', Bool.false_eq_true, ↓reduceIte]
        have value := lookup n fresh'
        cases found : functions[n]? with
        | none =>
          simp only [found, Option.map_none] at value
          simp [← value] at ok
        | some f =>
          simp only [found, Option.map_some] at value
          simp only [← value, Bind.bind, Option.bind] at ok
          dsimp only
          rw [moreCalls]
          apply ih _ (n :: seen) _ _ _ _ ok
          · intro a
            by_cases e : n = a
            · simp [e]
            · have no : (n == a) = false := beq_eq_false_iff_ne.mpr e
              simp [Std.HashSet.contains_insert, no, visitedEq, Ne.symm e]
          · intro a absent
            simp only [List.contains_cons, Bool.or_eq_false_iff] at absent
            have prior := absent.2
            have ne : n ≠ a := by
              intro e
              subst a
              simp at absent
            rw [Std.HashMap.getElem?_erase]
            simp [ne, lookup a prior]

def callMap (fs : Array Function) : Std.HashMap Name Function :=
  fs.foldl (fun acc f => acc.insert f.name f) (Std.HashMap.emptyWithCapacity fs.size)

def callGraph (fs : Array Function) : Graph :=
  fs.toList.foldl (fun acc f => (f.name, functionCalls f []) :: acc) []

theorem mapLookup (fs : Array Function) (a : Name) :
    ((callMap fs)[a]?).map (fun f => functionCalls f []) = (callGraph fs).lookup a := by
  have folded (xs : List Function) (m : Std.HashMap Name Function) (g : Graph)
      (h : ∀ a, (m[a]?).map (fun f => functionCalls f []) = g.lookup a) :
      ∀ a, ((xs.foldl (fun (t : Std.HashMap Name Function) f => t.insert f.name f) m)[a]?).map
          (fun f => functionCalls f []) =
        (xs.foldl (fun (t : Graph) f => (f.name, functionCalls f []) :: t) g).lookup a := by
    induction xs generalizing m g with
    | nil => exact h
    | cons f xs ih =>
      simp only [List.foldl_cons]
      apply ih
      intro k
      simp only [Std.HashMap.getElem?_insert, List.lookup_cons]
      by_cases eq : f.name = k
      · simp [eq]
      · have no : (k == f.name) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
        simp [eq, no, h]
  simp only [callMap, callGraph, ← Array.foldl_toList]
  exact folded _ _ _ (by simp) _

theorem pruneGraph (m : Fir.Wasm.Module) (exports : Array Name) (seen : List Name)
    (imports : m.imports = #[]) (inits : m.initializers = #[])
    (published : ∀ n ∈ exports, m.exports.contains n = true)
    (roots : ∀ n ∈ exports, (callMap m.functions).contains n = true)
    (reach : ∀ (i v : Std.HashSet Name), (∀ n, v.contains n = false) →
      ∃ s, reachableNames (callMap m.functions) i exports.toList v = .ok s ∧
        ∀ n, s.contains n = seen.contains n) :
    ResidentDeadCode.pruneToExports m exports false =
      .ok (recollect { m with functions := m.functions.filter (fun f => seen.contains f.name), exports }) := by
  let check (p : Name → Bool) (err : Name → ResidentDeadCode.PruneError)
      (h : ∀ n ∈ exports, p n = true) :
      (forIn exports () fun n _ => do
        unless p n do throw (err n)
        pure (ForInStep.yield ())) = (Except.ok () : Except ResidentDeadCode.PruneError PUnit) := by
    apply forIn_ok_of_yield
    intro n hn
    simp [h n hn, pure, Except.pure]
  unfold ResidentDeadCode.pruneToExports
  rw [check _ _ published]
  simp only [Bind.bind, Except.bind]
  unfold ResidentDeadCode.prune
  simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind]
  erw [check _ _ roots]
  obtain ⟨s, good, membership⟩ := reach _ (Std.HashSet.emptyWithCapacity _) (by simp)
  erw [good]
  simp only [imports, inits, Array.filter_empty, membership]
  simp [Module.cacheGlobalKinds, recollect]
  rw [remapFunctions_empty]

private theorem arrayForM {α ε : Type} (fs : Array α) (f : α → Except ε PUnit) :
    fs.forM f = fs.toList.forM f := by
  obtain ⟨l⟩ := fs
  rw [Array.forM_eq_forM, List.forM_toArray]

/-- Collect validated function rows in their original order. -/
theorem validateRows (m : Fir.Wasm.Module) (rows : List Function)
    (each : ∀ f ∈ rows, validateFunction m f = .ok ()) :
    rows.forM (validateFunction m) = .ok () := by
  induction rows with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.forM_eq_forM, List.forM_cons, each f (List.mem_cons_self ..), Bind.bind, Except.bind]
    exact ih fun g h => each g (List.mem_cons_of_mem _ h)

theorem moduleValidOfRows (m : Fir.Wasm.Module)
    (shape : validateModuleShape m = .ok ())
    (cache : validateLazyCacheInitializers m = .ok ())
    (rows : m.functions.toList.forM (validateFunction m) = .ok ()) :
    validateModule m = .ok () := by
  unfold validateModuleShape at shape
  simp only [validateModule, shape, cache, Bind.bind, Except.bind]
  exact (arrayForM m.functions (validateFunction m)).trans rows

end FirBlueprint.Targets.ResidentLinkFacts
