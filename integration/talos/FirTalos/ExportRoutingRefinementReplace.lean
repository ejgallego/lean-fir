module

public import FirTalos.ExportRoutingRefinementLookups
import all Fir.Wasm.Emit.CachedExport

/-!
# One change of the symbolic definition table

The replacement inherits the old signature. The only new index is
immediately after the old table, and the chosen name resolves to precisely
that index even when the preferred name was in use.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

open private freshEvaluator_not_used from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (freshEvaluator)

variable {m n : Fir.Wasm.Module} {p : Plan} {i j : Nat} {s : Slot}

def replace (n : Fir.Wasm.Module) (i : Nat) (s : Slot) : Fir.Wasm.Module :=
  let f := n.functions[i]!
  let alias := freshEvaluator n s.name
  let load := {f with locals := #[], body := loadBody s.name s.slot s.kind alias}
  {n with functions := (n.functions.set! i load).push {f with name := alias}}

@[simp] theorem replace_size (n : Fir.Wasm.Module) (i : Nat) (s : Slot) :
    (replace n i s).functions.size = n.functions.size + 1 := by
  simp [replace]

theorem replace_old (s : Slot) (hj : j < n.functions.size) (other : j ≠ i) :
    (replace n i s).functions[j]! = n.functions[j]! := by
  have hj' : j < (replace n i s).functions.size := by simp; omega
  apply Option.some.inj
  rw [← Array.getElem?_eq_some_getElem! _ _ hj', ← Array.getElem?_eq_some_getElem! _ _ hj]
  simp [replace, Array.getElem?_push, Nat.ne_of_lt hj, Ne.symm other]

theorem replace_new (s : Slot) (hi : i < n.functions.size) :
    (replace n i s).functions[i]! = {n.functions[i]! with
      locals := #[], body := loadBody s.name s.slot s.kind (freshEvaluator n s.name)} := by
  have hi' : i < (replace n i s).functions.size := by simp; omega
  apply Option.some.inj
  rw [← Array.getElem?_eq_some_getElem! _ _ hi']
  simp [replace, Array.getElem?_push, Nat.ne_of_lt hi, hi]

theorem replace_last (n : Fir.Wasm.Module) (i : Nat) (s : Slot) :
    (replace n i s).functions[n.functions.size]! =
      {n.functions[i]! with name := freshEvaluator n s.name} := by
  have lt : n.functions.size < (replace n i s).functions.size := by simp
  apply Option.some.inj
  rw [← Array.getElem?_eq_some_getElem! _ _ lt]
  simp only [replace, Array.getElem?_push, Array.size_set!, ite_true]

theorem replace_extends (n : Fir.Wasm.Module) (i : Nat) (s : Slot) :
    Extends n (replace n i s) := by
  refine ⟨rfl, by simp, ?_, ?_, ?_⟩
  all_goals
    intro j hj
    by_cases eq : j = i
    · subst j; rw [replace_new s hj]
    · rw [replace_old s hj eq]

theorem replace_names (n : Fir.Wasm.Module) (i : Nat) (s : Slot) :
    (replace n i s).functions.map (·.name) =
      (n.functions.map (·.name)).push (freshEvaluator n s.name) := by
  apply Array.ext (by simp)
  intro j hj _
  rw [Array.size_map] at hj
  have e := replace_extends n i s
  simp only [Array.getElem_map, Array.getElem_push]
  split
  next h =>
    simp at h
    rw [← atBang hj, e.names j h, atBang h]
  next h =>
    simp at h
    rw [replace_size] at hj
    have eq : j = n.functions.size := by omega
    rw [← atBang (show j < (replace n i s).functions.size by simpa using hj), eq, replace_last]

theorem replace_call (n : Fir.Wasm.Module) (i : Nat) (s : Slot) :
    callIndex? (replace n i s) (.declaration (freshEvaluator n s.name)) =
      some (n.imports.size + n.functions.size) := by
  have fresh := freshEvaluator_not_used n s.name
  rw [Array.mem_append, not_or] at fresh
  have no : findImportTarget? (replace n i s) (.declaration (freshEvaluator n s.name)) = none := by
    apply Array.findIdx?_eq_none_iff.mpr
    intro imp mem
    apply Bool.eq_false_iff.mpr
    intro eq
    exact fresh.2 (Array.mem_filterMap.mpr ⟨imp,mem,beq_iff_eq.mp eq⟩)
  have idx : (replace n i s).functions.findIdx? (·.name == freshEvaluator n s.name) =
      some n.functions.size := by
    apply select (by simp)
    · simp only [replace_last, beq_self_eq_true]
    · intro j hj
      rw [(replace_extends n i s).names j hj, atBang hj]
      intro eq
      exact fresh.1 (Array.mem_map.mpr ⟨_, Array.getElem_mem hj, beq_iff_eq.mp eq⟩)
  simp only [callIndex?, no, findFunctionTarget?, idx]
  rfl

theorem Plan.fresh_eq (imports : n.imports = m.imports)
    (names : p.names = n.functions.map (·.name)) (name : Name) :
    p.fresh m name = freshEvaluator n name := by
  simp only [Plan.fresh, freshEvaluator, Array.map_map, names, imports, Function.comp_def]

end FirTalos.ExportRoutingRefinement
