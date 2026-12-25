import FirTalos.ExportRoutingRefinementImage

/-!
# Which calls can change?

For each original definition there is a finite path of zero or more
guards ending at that same definition. All guards on the path refer to
the same public name, initializer slot, result kind and persistence call.
This includes requests with repetitions: we never rely on reflexivity of
the compiler's opaque instruction comparator.
-/

set_option autoImplicit false

namespace FirTalos.ExportRoutingRefinement

open Lean Fir.Wasm Fir.Wasm.Emit.CachedExport

variable {m : Fir.Wasm.Module} {p : Plan} {i : Nat} {names : List Name}
  {name : Name} {entries : Array Name} {s : Slot} {alias : Name} {r : Row}

/-- A guard is for a requested original definition, with exactly its
declared slot and result kind. -/
structure ForEntry (m : Fir.Wasm.Module) (names : List Name) (i : Nat) (s : Slot) : Prop where
  requested : s.name ∈ names
  selected : m.functions.findIdx? (·.name == s.name) = some i
  kind : m.functions[i]!.results[0]? = some s.kind
  valid : s.Valid m

/-- Follow evaluator numbers, stopping at the original unmodified code.
The inductive witness rules out a cycle of added dispatch entries. -/
inductive Path (m : Fir.Wasm.Module) (names : List Name) (p : Plan) (i : Nat) : Row → Prop
  | original : Path m names p i (.original i)
  | cached {s : Slot} {alias : Name} (entry : ForEntry m names i s)
      (privateIndex : m.functions.size ≤ s.evaluator) (inTable : s.evaluator < p.names.size)
      (rest : Path m names p i (p.row s.evaluator)) :
      Path m names p i (.cached s alias)

theorem ForEntry.name_eq (h : ForEntry m names i s) : m.functions[i]!.name = s.name :=
  beq_iff_eq.mp (ExportRoutingRefinement.selected h.selected).2.1

theorem ForEntry.initializer (h : ForEntry m names i s) : s.name ∈ m.initializers := by
  obtain ⟨lt,eq,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp h.valid.slot
  rw [← beq_iff_eq.mp eq]
  exact Array.getElem_mem lt

theorem ForEntry.unique {t : Slot} (a : ForEntry m names i s) (b : ForEntry m names i t) :
    s.name = t.name ∧ s.slot = t.slot ∧ s.kind = t.kind ∧ s.mark = t.mark := by
  have same := a.name_eq.symm.trans b.name_eq
  have kind := Option.some.inj (a.kind.symm.trans b.kind)
  refine ⟨same, Option.some.inj ?_, kind, Option.some.inj ?_⟩
  · rw [← a.valid.slot, ← b.valid.slot, same]
  · rw [← a.valid.mark, ← b.valid.mark, same, kind]

private theorem Path.keep (path : Path m names p i r) {j : Nat}
    (hj : j < m.functions.size) (next : Slot) (fresh : Name) :
    Path m names (p.install j next fresh) i r := by
  induction path with
  | original => exact .original
  | @cached s _ entry lo hi _ ih =>
    apply Path.cached entry lo (by simp [Plan.install]; omega)
    have diff : s.evaluator ≠ j := by omega
    simpa only [Plan.install, ite_eq_right diff, ite_eq_right (Nat.ne_of_lt hi)] using ih

private structure Paths (m : Fir.Wasm.Module) (names : List Name) (p : Plan) : Prop where
  size : m.functions.size ≤ p.names.size
  atIndex : ∀ i, i < m.functions.size → Path m names p i (p.row i)

private theorem Paths.install (paths : Paths m names p) (entry : ForEntry m names i s)
    (next : s.evaluator = p.names.size) (fresh : Name) :
    Paths m names (p.install i s fresh) := by
  have hi := (selected entry.selected).1
  have size := paths.size
  refine ⟨by simp [Plan.install]; omega, ?_⟩
  intro j hj
  by_cases same : j = i
  · subst j
    have newRow : (p.install i s fresh).row i = .cached s fresh := by simp [Plan.install]
    rw [newRow]
    apply Path.cached entry (by omega) (by simp [Plan.install]; omega)
    have moved : (p.install i s fresh).row s.evaluator = p.row i := by
      simp [Plan.install, next, show p.names.size ≠ i by omega]
    rw [moved]
    exact (paths.atIndex i hi).keep hi s fresh
  · have oldRow : (p.install i s fresh).row j = p.row j := by
      simp [Plan.install, same, show j ≠ p.names.size by omega]
    rw [oldRow]
    exact (paths.atIndex j hj).keep hi s fresh

private theorem Paths.step (paths : Paths m names p) (mem : name ∈ names) :
    Paths m names (Plan.request m p name) := by
  unfold Plan.request
  dsimp only [Id.run, pure]
  split
  · rename_i slot init
    split
    · rename_i index found
      split
      · rename_i kind result
        split
        · exact paths
        · split
          · rename_i mark call
            exact paths.install ⟨mem, found, result, init, call⟩ rfl _
          · exact paths
      · exact paths
    · exact paths
  · exact paths

private theorem Paths.fold (paths : Paths m names p) (xs : List Name)
    (subset : ∀ x ∈ xs, x ∈ names) :
    Paths m names (xs.foldl (Plan.request m) p) := by
  induction xs generalizing p with
  | nil => exact paths
  | cons x xs ih =>
    exact ih (paths.step (subset x (by simp))) (fun y h => subset y (List.mem_cons_of_mem _ h))

theorem plan_path (m : Fir.Wasm.Module) (entries : Array Name) (hi : i < m.functions.size) :
    Path m entries.toList (plan m entries) i ((plan m entries).row i) := by
  have empty : Paths m entries.toList (.empty m) :=
    ⟨by simp [Plan.empty], fun _ _ => .original⟩
  exact (empty.fold entries.toList (fun _ h => h)).atIndex i hi

/-- Every original body survives at some index reachable from its own
public dispatch entry. No requirement on the order of requests. -/
theorem Path.original_index (walk : Path m names p i r) :
    r = .original i ∨ ∃ j, j < p.names.size ∧ p.row j = .original i := by
  induction walk with
  | original => exact .inl rfl
  | @cached s _ _ _ inside _ ih =>
    rcases ih with plain | moved
    · exact .inr ⟨s.evaluator,inside,plain⟩
    · exact .inr moved

theorem plan_unchanged (hi : i < m.functions.size)
    (free : m.functions[i]!.name ∉ m.initializers ∨ m.functions[i]!.name ∉ entries) :
    (plan m entries).row i = .original i := by
  have path := plan_path m entries hi
  generalize (plan m entries).row i = row at path ⊢
  cases path with
  | original => rfl
  | cached entry =>
    rw [entry.name_eq] at free
    exact (free.elim (· entry.initializer) (· (Array.mem_toList_iff.mp entry.requested))).elim

/-- Without any requested initializer rows the entire protocol degenerates
to the original machine, even if other declarations have slots. -/
theorem plan_empty
    (free : ∀ x ∈ entries, x ∉ m.initializers) : plan m entries = .empty m := by
  unfold plan
  generalize hx : entries.toList = xs
  have miss : ∀ x ∈ xs, x ∉ m.initializers := by simpa [← hx] using free
  clear hx
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have none : m.initializers.findIdx? (· == x) = none := by
      refine Array.findIdx?_eq_none_iff.mpr ?_
      intro y hy
      exact Bool.eq_false_iff.mpr fun eq => miss x (by simp) (beq_iff_eq.mp eq ▸ hy)
    have skip : Plan.request m (.empty m) x = .empty m := by simp [Plan.request, none]
    rw [List.foldl_cons,skip]
    exact ih (fun y h => miss y (List.mem_cons_of_mem _ h))


/-- A request that would require a new guard at the original definition. -/
def NeedsGuard (m : Fir.Wasm.Module) (i : Nat) (name : Name) : Prop :=
  ∃ slot kind mark, m.initializers.findIdx? (· == name) = some slot ∧
    m.functions.findIdx? (·.name == name) = some i ∧
    m.functions[i]!.results[0]? = some kind ∧
    callIndex? m (.runtime (.cacheSet name kind)) = some mark ∧
    hasGuard name slot kind m.functions[i]!.body = false

private theorem Paths.original_step (paths : Paths m names p) (hi : i < m.functions.size)
    (x : Name) :
    (Plan.request m p x).row i = .original i ↔ p.row i = .original i ∧ ¬ NeedsGuard m i x := by
  have bound := Nat.lt_of_lt_of_le hi paths.size
  constructor
  · intro h
    have original : p.row i = .original i := by
      unfold Plan.request at h
      dsimp only [Id.run, pure] at h
      repeat' first | exact h | split at h
      simp only [Plan.install, ite_eq_right (Nat.ne_of_lt bound)] at h
      split at h
      · contradiction
      · exact h
    refine ⟨original, ?_⟩
    rintro ⟨slot,kind,mark,init,found,result,call,guard⟩
    simp [Plan.request,init,found,result,call,original,Row.symbolic,guard,Plan.install] at h
  · rintro ⟨original,no⟩
    unfold Plan.request
    dsimp only [Id.run, pure]
    split
    next slot init =>
      split
      next j found =>
        split
        next kind result =>
          split
          · exact original
          next change =>
            split
            next mark call =>
              by_cases same : i = j
              · subst j
                rw [original] at change
                exact (no ⟨slot,kind,mark,init,found,result,call,Bool.eq_false_iff.mpr change⟩).elim
              · simp [Plan.install, same, Nat.ne_of_lt bound, original]
            next => exact original
        next => exact original
      next => exact original
    next => exact original

/-- Exact classification, including imports, unselected initializers,
already installed guards, and any number of duplicate requests. -/
theorem plan_original_iff (hi : i < m.functions.size) :
    (plan m entries).row i = .original i ↔ ∀ x ∈ entries, ¬ NeedsGuard m i x := by
  have fold : ∀ (xs : List Name) (p : Plan), Paths m entries.toList p →
      (∀ x ∈ xs, x ∈ entries.toList) →
      ((xs.foldl (Plan.request m) p).row i = .original i ↔
        p.row i = .original i ∧ ∀ x ∈ xs, ¬ NeedsGuard m i x) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro p paths sub
      rw [List.foldl_cons, ih _ (paths.step (sub x (by simp)))
        (fun y h => sub y (List.mem_cons_of_mem _ h)), paths.original_step hi]
      simp [and_assoc]
  have start : Paths m entries.toList (.empty m) :=
    ⟨by simp [Plan.empty], fun _ _ => .original⟩
  simpa [plan, Plan.empty] using fold entries.toList _ start (fun _ h => h)

end FirTalos.ExportRoutingRefinement
