module

public import Batteries.Tactic.OpenPrivate
public import Fir.Wasm.Emit.CachedExport
import all Fir.Wasm.Emit.CachedExport

/-!
# Uncached functions keep their bodies

Each routing step either returns the original module or updates one
initializer and appends an evaluator. All uncached rows keep their original
index and their full executable body throughout the fold.
-/

@[expose] public section

namespace FirTalos.HostedSteps

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport
open private singletonResult? from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (routeOne)

private theorem route_one_uncached
    {src out : Fir.Wasm.Module} {name : Name} {i : Nat} {fn : Fir.Wasm.Function}
    (ok : routeOne src name = .ok out)
    (atRow : src.functions[i]? = some fn)
    (free : fn.name ∉ src.initializers) :
    out.functions[i]? = some fn ∧ fn.name ∉ out.initializers := by
  by_cases same : src = out
  · subst out; exact ⟨atRow,free⟩
  cases slot : src.initializers.findIdx? (· == name) with
  | none =>
    simp [routeOne, slot, pure, Except.pure] at ok
    contradiction
  | some n =>
    cases found : src.functions.findIdx? (·.name == name) with
    | none =>
      simp [routeOne, slot, found, pure, Except.pure] at ok
      contradiction
    | some j =>
      obtain ⟨bound,eq⟩ := Array.getElem?_eq_some_iff.mp atRow
      obtain ⟨inBounds,selected,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
      have distinct : j ≠ i := by
        intro e
        subst j
        obtain ⟨lt,isName,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp slot
        have equality := beq_iff_eq.mp selected
        rw [eq] at equality
        exact free (by rw [equality, ← beq_iff_eq.mp isName]; exact Array.getElem_mem lt)
      cases result : singletonResult? src.functions[j]!.results with
      | none => simp [routeOne, slot, found, result] at ok
      | some kind =>
        cases op : src.runtimeOperations.contains (.cacheSet name kind) with
        | false =>
          have absent : Fir.Wasm.RuntimeOp.cacheSet name kind ∉ src.runtimeOperations := by
            intro member
            have present : src.runtimeOperations.contains (.cacheSet name kind) = true :=
              Array.contains_eq_true_of_mem member
            rw [op] at present
            contradiction
          simp [routeOne, slot, found, result, absent] at ok
          contradiction
        | true =>
          have present : Fir.Wasm.RuntimeOp.cacheSet name kind ∈ src.runtimeOperations :=
            Array.mem_of_contains_eq_true op
          simp [routeOne, slot, found, result, present] at ok
          split at ok
          · split at ok
            · injection ok; contradiction
            · injection ok with outEq
              subst out
              simp [Array.getElem?_push, Nat.ne_of_lt bound, distinct, atRow, free]
          · injection ok with outEq
            subst out
            simp [Array.getElem?_push, Nat.ne_of_lt bound, distinct, atRow, free]

/-- An uncached definition stays at the same index for any list of
exports, including repeated requests and unrelated cached constants. -/
theorem route_uncached {src out : Fir.Wasm.Module} {entries : Array Name}
    {i : Nat} {fn : Fir.Wasm.Function}
    (ok : route src entries = .ok out)
    (atRow : src.functions[i]? = some fn)
    (free : fn.name ∉ src.initializers) :
    out.functions[i]? = some fn := by
  unfold route at ok
  rw [← Array.foldlM_toList] at ok
  generalize entries.toList = names at ok
  induction names generalizing src with
  | nil => cases ok; exact atRow
  | cons n names ih =>
    rw [List.foldlM_cons] at ok
    cases result : routeOne src n with
    | error => simp [result, bind, Except.bind] at ok
    | ok next =>
      obtain ⟨preserved,nextFree⟩ := route_one_uncached result atRow free
      rw [result] at ok
      exact ih preserved nextFree ok

end FirTalos.HostedSteps
