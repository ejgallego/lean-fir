module

public import FirTalos.ExportRoutingRefinementPlan

/-!
# What appending evaluators preserves

Only lookups that already succeed are preserved. A previously unknown
name may become the name of a private evaluator. Successful translation
of a body is enough to restrict all its calls to the former class.
-/

@[expose] public section

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

variable {m n out : Fir.Wasm.Module} {i : Nat} {name : Name}

theorem atBang {α : Type} [Inhabited α] {xs : Array α} {i : Nat} (h : i < xs.size) :
    xs[i]! = xs[i] :=
  Option.some.inj ((Array.getElem?_eq_some_getElem! xs i h).symm.trans
    (Array.getElem?_eq_some_getElem xs i h))

theorem selected {α : Type} [Inhabited α] {xs : Array α} {f : α → Bool}
    (found : xs.findIdx? f = some i) :
    i < xs.size ∧ f xs[i]! = true ∧ ∀ j, j < i → f xs[j]! ≠ true := by
  obtain ⟨h,yes,no⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
  refine ⟨h, by rwa [atBang h], fun j hj => ?_⟩
  rw [atBang (Nat.lt_trans hj h)]
  exact no j hj

theorem select {α : Type} [Inhabited α] {xs : Array α} {f : α → Bool}
    (h : i < xs.size) (yes : f xs[i]! = true) (no : ∀ j, j < i → f xs[j]! ≠ true) :
    xs.findIdx? f = some i := by
  refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨h, by rwa [← atBang h], fun j hj => ?_⟩
  rw [← atBang (Nat.lt_trans hj h)]
  exact no j hj

theorem foundRow {α : Type} [Inhabited α] {xs : Array α} {f : α → Bool}
    (found : xs.findIdx? f = some i) : xs.find? f = some xs[i]! := by
  obtain ⟨h,eq⟩ := Array.findIdx?_eq_some_iff_findIdx_eq.mp found
  rw [Array.find?_eq_getElem?_findIdx, eq, Array.getElem?_eq_some_getElem! _ _ h]

/-- Earlier function names, signatures and the import prefix are stable.
The body of an earlier declaration can and does change. -/
structure Extends (m n : Fir.Wasm.Module) : Prop where
  imports : n.imports = m.imports
  size : m.functions.size ≤ n.functions.size
  names : ∀ i, i < m.functions.size → n.functions[i]!.name = m.functions[i]!.name
  params : ∀ i, i < m.functions.size → n.functions[i]!.params = m.functions[i]!.params
  results : ∀ i, i < m.functions.size → n.functions[i]!.results = m.functions[i]!.results

theorem Extends.refl (m : Fir.Wasm.Module) : Extends m m :=
  ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Extends.trans (a : Extends m n) (b : Extends n out) : Extends m out :=
  ⟨b.imports.trans a.imports, Nat.le_trans a.size b.size,
   fun j hj => (b.names j (Nat.lt_of_lt_of_le hj a.size)).trans (a.names j hj),
   fun j hj => (b.params j (Nat.lt_of_lt_of_le hj a.size)).trans (a.params j hj),
   fun j hj => (b.results j (Nat.lt_of_lt_of_le hj a.size)).trans (a.results j hj)⟩

theorem Extends.index (e : Extends m n)
    (found : m.functions.findIdx? (·.name == name) = some i) :
    n.functions.findIdx? (·.name == name) = some i := by
  obtain ⟨h,yes,no⟩ := selected found
  apply select (Nat.lt_of_lt_of_le h e.size)
  · rw [e.names i h]
    exact yes
  · intro j hj
    rw [e.names j (Nat.lt_trans hj h)]
    exact no j hj

theorem Extends.signature (e : Extends m n)
    (found : m.functions.findIdx? (·.name == name) = some i) :
    m.callSignature? (.declaration name) = n.callSignature? (.declaration name) := by
  have h := (selected found).1
  simp only [Fir.Wasm.Module.callSignature?, e.imports, foundRow found, foundRow (e.index found),
    Fir.Wasm.Function.signature, Option.map, e.results i h, e.params i h]

theorem Extends.call (e : Extends m n) (t : CallTarget) (idx : Nat)
    (found : callIndex? m t = some idx) :
    callIndex? n t = some idx ∧ m.callSignature? t = n.callSignature? t := by
  have imp : findImportTarget? n t = findImportTarget? m t := by
    simp only [findImportTarget?, e.imports]
  cases t with
  | runtime op =>
    exact ⟨imp.trans found, by simp only [Fir.Wasm.Module.callSignature?, e.imports]⟩
  | declaration x =>
    cases hi : findImportTarget? m (.declaration x) with
    | some j =>
      have lookup : m.imports.findIdx? (·.declaration? == some x) = some j := hi
      simp only [callIndex?, imp, hi] at found ⊢
      exact ⟨found, by simp only [Fir.Wasm.Module.callSignature?, e.imports, foundRow lookup]⟩
    | none =>
      cases hf : m.functions.findIdx? (·.name == x) with
      | none => simp [callIndex?, hi, findFunctionTarget?, hf] at found
      | some j =>
        refine ⟨?_,e.signature hf⟩
        simpa only [callIndex?, imp, findFunctionTarget?, e.imports, e.index hf, hf] using found


/-- A successful initializer lookup cannot be affected by making a
previously unbound name private to the extended module. -/
theorem Extends.known (e : Extends m n)
    (known : m.callSignature? (.declaration name) ≠ none) :
    m.callSignature? (.declaration name) = n.callSignature? (.declaration name) := by
  cases cur : m.functions.findIdx? (·.name == name) with
  | some j => exact e.signature cur
  | none =>
    have no : m.functions.find? (·.name == name) = none := by
      apply Array.find?_eq_none.mpr
      intro f mem
      rw [Array.findIdx?_eq_none_iff.mp cur f mem]
      decide
    cases imp : m.imports.find? (·.declaration? == some name) with
    | none => simp [Fir.Wasm.Module.callSignature?, imp, no] at known
    | some r => simp [Fir.Wasm.Module.callSignature?, e.imports, imp]

private theorem foldOn {α β : Type} {xs : List α} {f g : β → α → β} {acc : β}
    (step : ∀ x ∈ xs, ∀ a, f a x = g a x) : xs.foldl f acc = xs.foldl g acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons, List.foldl_cons, step x (by simp)]
    exact ih (fun y h => step y (List.mem_cons_of_mem _ h))

theorem Extends.cache (e : Extends m n) (valid : validateModule m = .ok ())
    (same : n.initializers = m.initializers) : m.cacheGlobalKinds = n.cacheGlobalKinds := by
  unfold Fir.Wasm.Module.cacheGlobalKinds
  rw [same, ← Array.foldl_toList, ← Array.foldl_toList]
  apply foldOn
  intro x mem _
  obtain ⟨_,kind⟩ := initializerResultKind_of_validateModule valid mem
  rw [e.known (name := x) (by intro h; rw [h] at kind; contradiction)]

end FirTalos.ExportRoutingRefinement
