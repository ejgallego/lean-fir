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

/-- `ρ` gives the globals of `m` their places in `n`. -/
structure Places (m n : Fir.Wasm.Module) (ρ : Nat → Nat) : Prop where
  /-- The globals of the runtime keep their order behind the slots. -/
  runtime : ∀ i, m.cacheGlobalKinds.size ≤ i → ρ i = n.cacheGlobalKinds.size + (i - m.cacheGlobalKinds.size)
  /-- A slot that is there belongs to the same constant. -/
  slot : ∀ i, i < m.cacheGlobalKinds.size → ρ i < n.cacheGlobalKinds.size + n.globals.size →
    ∃ (k : Nat) (name : Name), m.initializers[i / 2]? = some name ∧ n.initializers[k]? = some name ∧ ρ i = 2 * k + i % 2

theorem Places.refl (m : Fir.Wasm.Module) (pairs : m.cacheGlobalKinds.size = 2 * m.initializers.size) : Places m m id where
  runtime i le := by simp only [id]; omega
  slot i lt _ := by
    have half : i / 2 < m.initializers.size := by omega
    exact ⟨i / 2, _, Array.getElem?_eq_getElem half, Array.getElem?_eq_getElem half, by simp only [id]; omega⟩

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

theorem prune_table {m n : Fir.Wasm.Module} {exports : Array Name}
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok n) : ∃ live names at_ old new,
      Pruned m n live (place names at_ old new (n.cacheGlobalKinds.size + n.globals.size)) ∧
      ∀ i, (old ≤ i → place names at_ old new (n.cacheGlobalKinds.size + n.globals.size) i = new + (i - old)) ∧
        (i < old → place names at_ old new (n.cacheGlobalKinds.size + n.globals.size) i < n.cacheGlobalKinds.size + n.globals.size →
          ∃ (k : Nat) (name : Name), m.initializers[i / 2]? = some name ∧ n.initializers[k]? = some name ∧
            place names at_ old new (n.cacheGlobalKinds.size + n.globals.size) i = 2 * k + i % 2) ∧ old = m.cacheGlobalKinds.size ∧
        new = (Fir.Wasm.Module.cacheGlobalKinds { m with functions := m.functions.filter fun f => live f.name, initializers := n.initializers }).size := by
  unfold ResidentDeadCode.pruneToExports ResidentDeadCode.prune at ok
  peel ok
  all_goals
    cases ok
    have := fun gone => remapFunctions gone (mapM_at (by assumption))
    simp only [Array.toList_filter] at this
    refine ⟨_, _, _, _, _, ⟨this _, rfl, rfl⟩, fun i => ⟨fun le => ?_, fun lt alive => ?_, rfl, rfl⟩⟩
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

/-- Pruning drops functions and constants that nothing reaches, and every global that is left has its place. -/
theorem prune_ends {m n : Fir.Wasm.Module} {exports : Array Name}
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok n) : ∃ live ρ, Pruned m n live ρ ∧ (Full m → Full n → Places m n ρ) := by
  obtain ⟨live, names, at_, old, new, pruned, each⟩ := prune_table ok
  refine ⟨live, _, pruned, fun full full' => ?_⟩
  have size : new = n.cacheGlobalKinds.size := by
    rw [(each 0).2.2.2, full'.pairs]
    refine Full.pairs (m := { m with functions := _, initializers := _ }) fun name mem => ?_
    have mem : name ∈ n.initializers := mem
    rw [pruned.initializers] at mem
    obtain ⟨mem, alive⟩ := Array.mem_filter.mp mem
    obtain ⟨s, found, some_⟩ := full name mem
    refine ⟨s, ?_, some_⟩
    rw [← found]
    simp only [Fir.Wasm.Module.callSignature?, Array.find?_filter]
    split
    · rfl
    · congr 2
      funext f
      by_cases same : f.name = name
      · simp [same, alive]
      · simp [same]
  obtain ⟨_, _, rfl, _⟩ := each 0
  exact ⟨fun i le => size ▸ (each i).1 le, fun i lt alive => (each i).2.1 lt alive⟩

theorem prune_places {m n : Fir.Wasm.Module} {exports : Array Name} (full : Full m) (full' : Full n)
    (ok : ResidentDeadCode.pruneToExports m exports false = .ok n) : ∃ live ρ, Pruned m n live ρ ∧ Places m n ρ :=
  let ⟨live, ρ, pruned, places⟩ := prune_ends ok
  ⟨live, ρ, pruned, places full full'⟩

/-- `last_moves`, and where the globals are. -/
theorem last_places {x out : Fir.Wasm.Module}
    (last : x = out ∨ ∃ exports, ResidentDeadCode.pruneToExports x exports false = .ok out) :
    ∃ ρ, Moves x out ρ ∧ (Full x → Full out → Places x out ρ) := by
  rcases last with rfl | ⟨exports, pruned⟩
  · exact ⟨id, fun f mem _ => by rw [regl_id]; exact mem, fun full _ => .refl _ full.pairs⟩
  · obtain ⟨live, ρ, P, places⟩ := prune_ends pruned
    refine ⟨ρ, fun f mem there => ?_, places⟩
    have alive : live f.name = true := by
      obtain ⟨g, memG, same⟩ := there
      rw [← Array.mem_toList_iff, P.functions] at memG
      obtain ⟨h, memH, rfl⟩ := List.mem_map.mp memG
      rw [← same]; exact (List.mem_filter.mp memH).2
    rw [← Array.mem_toList_iff, P.functions]
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨by simpa using mem, alive⟩, rfl⟩
end FirTalos.Linker
