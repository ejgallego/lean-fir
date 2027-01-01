module

public import FirTalos.ExportRoutingRefinementReplace
import all Fir.Wasm.Emit.CachedExport

/-!
# Relating dispatch to the symbolic function table

This invariant covers **all** definition indices, including private
evaluators and indices beyond the table. A row's original index or
its two call targets remain meaningful when later requests add new
evaluators. No intermediate module has to pass the adapter again.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

open private freshEvaluator_not_used from Fir.Wasm.Emit.CachedExport
open Fir.Wasm.Emit.CachedExport (freshEvaluator)

variable {m n out : Fir.Wasm.Module} {p : Plan} {i j : Nat} {s : Slot} {name : Name}

/-- The index and kind of a guard refer to the public initializer and the
corresponding cache operation in the original import table. -/
structure Slot.Valid (s : Slot) (m : Fir.Wasm.Module) : Prop where
  slot : m.initializers.findIdx? (· == s.name) = some s.slot
  mark : callIndex? m (.runtime (.cacheSet s.name s.kind)) = some s.mark

def Row.Valid (m n : Fir.Wasm.Module) : Row → Prop
  | .original j => j < m.functions.size
  | .cached s alias =>
      s.Valid m ∧ callIndex? n (.declaration alias) = some (m.imports.size + s.evaluator)

theorem Row.Valid.extend {r : Row} (h : r.Valid m n) (e : Extends n out) :
    r.Valid m out := by
  cases r with
  | original => exact h
  | cached s a => exact ⟨h.1, (e.call _ _ h.2).1⟩

/-- The image is a statement about symbolic rows and resolution only.
It makes no assumption about the behavior of the adapted module. -/
structure Image (m n : Fir.Wasm.Module) (p : Plan) : Prop where
  data : n = {m with functions := n.functions}
  stable : Extends m n
  names : p.names = n.functions.map (·.name)
  imported : ∀ name k, findImportTarget? m (.declaration name) = some k →
    m.functions.findIdx? (·.name == name) = none →
    n.functions.findIdx? (·.name == name) = none
  valid : ∀ j, j < n.functions.size → (p.row j).Valid m n
  row : ∀ j, j < n.functions.size →
    n.functions[j]! = (p.row j).symbolic m n.functions[j]!.name
  past : ∀ j, n.functions.size ≤ j → p.row j = .original j

theorem Image.empty (m : Fir.Wasm.Module) : Image m m (.empty m) :=
  ⟨rfl, .refl m, rfl, fun _ _ _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Image.length (img : Image m n p) : p.names.size = n.functions.size := by
  rw [img.names, Array.size_map]

theorem Image.initializers (img : Image m n p) : n.initializers = m.initializers := by
  rw [img.data]

theorem Image.operations (img : Image m n p) :
    n.runtimeOperations = m.runtimeOperations := by
  rw [img.data]

private theorem Image.imported_step (img : Image m n p)
    (i : Nat) (s : Slot) (name : Name) (k : Nat)
    (imp : findImportTarget? m (.declaration name) = some k)
    (no : m.functions.findIdx? (·.name == name) = none) :
    (replace n i s).functions.findIdx? (·.name == name) = none := by
  apply Array.findIdx?_eq_none_iff.mpr
  intro f mem
  apply Bool.eq_false_iff.mpr
  intro eq
  have named : name ∈ (replace n i s).functions.map (·.name) :=
    Array.mem_map.mpr ⟨f,mem,beq_iff_eq.mp eq⟩
  rw [replace_names, Array.mem_push] at named
  rcases named with earlier | rfl
  · obtain ⟨old,hit,h⟩ := Array.mem_map.mp earlier
    have miss := Array.findIdx?_eq_none_iff.mp (img.imported name k imp no) old hit
    simp [h] at miss
  · have fresh := freshEvaluator_not_used n s.name
    apply fresh
    rw [Array.mem_append, img.stable.imports]
    have found : m.imports.findIdx? (·.declaration? == some (freshEvaluator n s.name)) =
        some k := imp
    obtain ⟨bound,is,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    exact Or.inr (Array.mem_filterMap.mpr ⟨_,Array.getElem_mem bound,beq_iff_eq.mp is⟩)

theorem Image.install (img : Image m n p) (hi : i < n.functions.size)
    (params : n.functions[i]!.params = #[]) (results : n.functions[i]!.results = #[s.kind])
    (valid : s.Valid m) (next : s.evaluator = p.names.size) :
    Image m (replace n i s) (p.install i s (freshEvaluator n s.name)) := by
  have e := replace_extends n i s
  refine ⟨?_, img.stable.trans e, ?_, img.imported_step i s, ?_, ?_, ?_⟩
  · rw [img.data]; rfl
  · simp only [Plan.install, replace_names, img.names]
  · intro j hj
    rw [replace_size] at hj
    simp only [Plan.install, img.length]
    split
    · refine ⟨valid, ?_⟩
      rw [replace_call, img.stable.imports, next, img.length]
    · split
      · exact (img.valid i hi).extend e
      · exact (img.valid j (by omega)).extend e
  · intro j hj
    rw [replace_size] at hj
    simp only [Plan.install, img.length]
    split
    next eq =>
      subst j
      rw [replace_new s hi]
      simp only [Row.symbolic, params, results]
    next diff =>
      split
      next eq =>
        subst j
        rw [replace_last]
        have old := img.row i hi
        rw [old]
        cases p.row i <;> rfl
      next h =>
        have lt : j < n.functions.size := by omega
        rw [replace_old s lt diff]
        exact img.row j lt
  · intro j hj
    rw [replace_size] at hj
    simp only [Plan.install, img.length, ite_eq_right (show j ≠ i by omega),
      ite_eq_right (show j ≠ n.functions.size by omega)]
    exact img.past j (by omega)

end FirTalos.ExportRoutingRefinement
