import FirTalos.Binary.LinkerFinal

/-!
# Where pruning puts the globals

The module starts with two globals for each lazy constant, and the globals of the runtime follow. Pruning drops the constants that
nothing reaches and closes the gaps. So a slot that is still there belongs to the same constant, and the others keep their order.
-/

set_option autoImplicit false
namespace FirTalos.Linker
open Lean Fir.Wasm.Emit
open private remapGlobalIndex from Fir.Wasm.Emit.ResidentDeadCode
open FirTalos.Binary.CompiledAbi (mapM_at)
open private checkPostconditions from Fir.Wasm.Emit.ResidentLinker

/-- `ρ` gives the globals of `m` their places in `n`. The linker counts two slots for each constant
(`Module.cacheGlobalCount`), also in a module between its steps, where a constant can be without a declaration. -/
structure Places (m n : Fir.Wasm.Module) (ρ : Nat → Nat) : Prop where
  /-- The globals of the runtime keep their order behind the slots. -/
  runtime : ∀ i, m.cacheGlobalCount ≤ i → ρ i = n.cacheGlobalCount + (i - m.cacheGlobalCount)
  /-- A slot that is there belongs to the same constant. -/
  slot : ∀ i, i < m.cacheGlobalCount → ρ i < n.cacheGlobalKinds.size + n.globals.size →
    ∃ (k : Nat) (name : Name), m.initializers[i / 2]? = some name ∧ n.initializers[k]? = some name ∧ ρ i = 2 * k + i % 2
  /-- No global of the runtime goes away. -/
  globals : n.globals = m.globals
  /-- The constants of `n` are constants of `m`, in the same order. -/
  kept : ∃ live : Name → Bool, n.initializers = m.initializers.filter live
  /-- A constant that is still there has its slot. -/
  found : ∀ i (name : Name), i < m.cacheGlobalCount → m.initializers[i / 2]? = some name → name ∈ n.initializers →
    ∃ k, n.initializers[k]? = some name ∧ ρ i = 2 * k + i % 2

theorem Places.refl (m : Fir.Wasm.Module) : Places m m id where
  runtime i le := by simp only [id]; omega
  slot i lt _ := by
    have half : i / 2 < m.initializers.size := by unfold Fir.Wasm.Module.cacheGlobalCount at lt; omega
    exact ⟨i / 2, _, Array.getElem?_eq_getElem half, Array.getElem?_eq_getElem half, by simp only [id]; omega⟩
  globals := rfl
  kept := ⟨fun _ => true, (Array.filter_eq_self.mpr fun _ _ => rfl).symm⟩
  found i name _ at_ _ := ⟨i / 2, at_, by simp only [id]; omega⟩

/-- Every constant has a declaration with a result. Validation asks for it. -/
def Full (m : Fir.Wasm.Module) : Prop :=
  ∀ name ∈ m.initializers, ∃ s, m.callSignature? (.declaration name) = some s ∧ 0 < s.results.size

theorem Full.pairs {m : Fir.Wasm.Module} (full : Full m) : m.cacheGlobalKinds.size = 2 * m.initializers.size := by
  have fold : ∀ (xs : List Name) (ks : Array Fir.Wasm.AbiKind), (∀ n ∈ xs, n ∈ m.initializers) →
      (xs.foldl (init := ks) fun kinds name => match m.callSignature? (.declaration name) with
        | some signature => match signature.results[0]? with
          | some result => (kinds.push .uint32).push result
          | none => kinds
        | none => kinds).size = ks.size + 2 * xs.length := by
    intro xs
    induction xs with
    | nil => intro ks _; simp
    | cons x xs ih =>
      intro ks sub
      obtain ⟨s, found, some_⟩ := full x (sub x (by simp))
      rw [List.foldl_cons, ih _ fun n mem => sub n (by simp [mem]), found]
      simp only [Array.getElem?_eq_getElem some_, Array.size_push, List.length_cons]
      omega
  unfold Fir.Wasm.Module.cacheGlobalKinds
  rw [← Array.foldl_toList]
  exact (fold _ _ fun n mem => by simpa using mem).trans (by simp)

/-- The table of the new positions. -/
theorem indices_get {xs : List Name} : ∀ {n : Nat} {t : Std.HashMap Name Nat} {name : Name} {k : Nat},
    ((xs.zipIdx n).foldl (fun t (x : Name × Nat) => t.insert x.1 x.2) t).get? name = some k →
      t.get? name = some k ∨ ∃ i, xs[i]? = some name ∧ k = n + i := by
  induction xs with
  | nil => intro n t name k h; exact .inl h
  | cons x xs ih =>
    intro n t name k h
    rw [List.zipIdx_cons, List.foldl_cons] at h
    rcases ih h with old | ⟨i, at_, rfl⟩
    · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] at old
      split at old
      · next same => cases old; exact .inr ⟨0, by simpa using same, rfl⟩
      · exact .inl old
    · exact .inr ⟨i + 1, by simpa using at_, by omega⟩

/-- A name that is in the list has a position in the table. -/
theorem indices_some {xs : List Name} : ∀ {n : Nat} {t : Std.HashMap Name Nat} {name : Name},
    (t.get? name).isSome ∨ name ∈ xs → (((xs.zipIdx n).foldl (fun t (x : Name × Nat) => t.insert x.1 x.2) t).get? name).isSome := by
  induction xs with
  | nil => intro n t name h; exact h.resolve_right (by simp)
  | cons x xs ih =>
    intro n t name h
    rw [List.zipIdx_cons, List.foldl_cons]
    refine ih ?_
    by_cases same : x = name
    · subst same; exact .inl (by simp [Std.HashMap.get?_eq_getElem?])
    · rcases h with has | mem
      · exact .inl (by simpa [same, Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert] using has)
      · exact .inr ((List.mem_cons.mp mem).resolve_left (Ne.symm same))

/-- A constant that the new table has goes to its new slot. -/
theorem place_found {names xs : Array Name} {c old new gone i : Nat} {name : Name} (lt : i < old)
    (there : names[i / 2]? = some name) (mem : name ∈ xs) : ∃ k, xs[k]? = some name ∧
      place names (xs.zipIdx.foldl (fun t (x : Name × Nat) => t.insert x.1 x.2) (Std.HashMap.emptyWithCapacity c)) old new gone i =
        2 * k + i % 2 := by
  have some_ := indices_some (n := 0) (t := Std.HashMap.emptyWithCapacity c) (.inr (Array.mem_toList_iff.mpr mem))
  obtain ⟨k, key⟩ := Option.isSome_iff_exists.mp some_
  rcases indices_get key with none | ⟨j, at_, rfl⟩
  · simp at none
  · refine ⟨j, by rw [← Array.getElem?_toList]; exact at_, ?_⟩
    rw [← Array.foldl_toList, Array.toList_zipIdx]
    unfold place remapGlobalIndex
    rw [Std.HashMap.get?_eq_getElem?] at key
    simp [lt, there, key, pure, Except.pure]

theorem prune_table {m n : Fir.Wasm.Module} {exports : Array Name}
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok n) : ∃ live names at_ old new,
      Pruned m n live (place names at_ old new (n.cacheGlobalKinds.size + n.globals.size)) ∧
      ∀ i, (old ≤ i → place names at_ old new (n.cacheGlobalKinds.size + n.globals.size) i = new + (i - old)) ∧
        (i < old → place names at_ old new (n.cacheGlobalKinds.size + n.globals.size) i < n.cacheGlobalKinds.size + n.globals.size →
          ∃ (k : Nat) (name : Name), m.initializers[i / 2]? = some name ∧ n.initializers[k]? = some name ∧
            place names at_ old new (n.cacheGlobalKinds.size + n.globals.size) i = 2 * k + i % 2) ∧ old = m.cacheGlobalCount ∧
        new = n.cacheGlobalCount ∧
        (i < old → ∀ name : Name, m.initializers[i / 2]? = some name → name ∈ n.initializers →
          ∃ k, n.initializers[k]? = some name ∧
            place names at_ old new (n.cacheGlobalKinds.size + n.globals.size) i = 2 * k + i % 2) := by
  unfold ResidentDeadCode.pruneToExports ResidentDeadCode.prune at ok
  peel ok
  all_goals
    cases ok
    have := fun gone => remapFunctions gone (mapM_at (by assumption))
    simp only [Array.toList_filter] at this
    refine ⟨_, _, _, _, _, ⟨this _, rfl, rfl⟩, fun i => ⟨fun le => ?_, fun lt alive => ?_, rfl, rfl, fun lt name there mem => ?_⟩⟩
    · unfold place remapGlobalIndex
      rw [ite_eq_right (by omega)]
      rfl
    · unfold place at alive ⊢
      split at alive
      next j found =>
        unfold remapGlobalIndex at found
        rw [ite_eq_left lt] at found
        dsimp only at found
        split at found
        · next name there =>
          split at found
          · next k new =>
            cases found
            rw [← Array.foldl_toList, Array.toList_zipIdx] at new
            rcases indices_get new with none | ⟨i, at_, rfl⟩
            · simp at none
            · exact ⟨i, name, there, by rw [← Array.getElem?_toList]; exact at_, by simp⟩
          · cases found
        · cases found
      · exact absurd alive (by omega)
    · exact place_found lt there mem

/-- Pruning drops functions and constants that nothing reaches, and every global that is left has its place. -/
theorem prune_ends {m n : Fir.Wasm.Module} {exports : Array Name}
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok n) : ∃ live ρ, Pruned m n live ρ ∧ Places m n ρ := by
  obtain ⟨live, names, at_, old, new, pruned, each⟩ := prune_table ok
  obtain ⟨before, size, _⟩ := (each 0).2.2
  subst size before
  exact ⟨live, _, pruned, fun i le => (each i).1 le, fun i lt alive => (each i).2.1 lt alive, pruned.globals,
    ⟨live, by rw [← Array.toList_inj, pruned.initializers]⟩, fun i name lt => (each i).2.2.2.2 lt name⟩

theorem prune_places {m n : Fir.Wasm.Module} {exports : Array Name} (_ : Full m) (_ : Full n)
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok n) : ∃ live ρ, Pruned m n live ρ ∧ Places m n ρ :=
  prune_ends ok

/-- `last_moves`, and where the globals are. -/
theorem last_places {x out : Fir.Wasm.Module}
    (last : x = out ∨ ∃ exports, ResidentDeadCode.pruneToExports x exports false = .ok out) :
    ∃ ρ, Moves x out ρ ∧ Places x out ρ := by
  rcases last with rfl | ⟨exports, pruned⟩
  · exact ⟨id, fun f mem _ => by rw [regl_id]; exact mem, .refl _⟩
  · obtain ⟨live, ρ, P, places⟩ := prune_ends pruned
    refine ⟨ρ, fun f mem there => ?_, places⟩
    have alive : live f.name = true := by
      obtain ⟨g, memG, same⟩ := there
      rw [← Array.mem_toList_iff, P.functions] at memG
      obtain ⟨h, memH, rfl⟩ := List.mem_map.mp memG
      rw [← same]; exact (List.mem_filter.mp memH).2
    rw [← Array.mem_toList_iff, P.functions]
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨by simpa using mem, alive⟩, rfl⟩

theorem postconditions_valid {policy : ResidentLinker.Policy} {m : Fir.Wasm.Module}
    (ok : checkPostconditions policy m = .ok ()) : Fir.Wasm.validateModule m = .ok () := by
  cases valid : Fir.Wasm.validateModule m with
  | error error => simp [checkPostconditions, valid, Bind.bind, Except.bind] at ok
  | ok _ => rfl

/-- The linker checks its output. -/
theorem linkModule_valid {policy : ResidentLinker.Policy} {m out : Fir.Wasm.Module}
    (once : policy.validateEachStep = false) (ok : ResidentLinker.linkModule policy m = .ok out) :
    Fir.Wasm.validateModule out = .ok () := by
  unfold ResidentLinker.linkModule at ok
  cases public_ : policy.publicExports with
  | none =>
    simp only [public_, once] at ok
    peel ok
    cases ok
    cases ‹pure _ = Except.ok out›
    exact postconditions_valid (by assumption)
  | some exports =>
    simp only [public_, once] at ok
    peel ok
    cases ok
    exact postconditions_valid (by assumption)
end FirTalos.Linker
