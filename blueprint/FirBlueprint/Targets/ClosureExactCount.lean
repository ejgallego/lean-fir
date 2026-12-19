import Fir.LeanIR.Runtime

open Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

private def added (cell : HeapCell) (n : Nat) : HeapCell :=
  if cell.persistent then cell else {cell with rc := cell.rc + n}

private theorem added_zero (cell : HeapCell) : added cell 0 = cell := by
  simp [added]

private theorem added_add (cell : HeapCell) (n m : Nat) :
    added (added cell n) m = added cell (n + m) := by
  cases p : cell.persistent <;> simp [added, p, Nat.add_assoc]

/-- Only an object reference to this address contributes to a retain.
In particular, a reuse token does not contribute. -/
def retainsLocation (loc : Location) : Value → Bool
  | .object (.heap l) => l == loc
  | _ => false

/-- Absence of the reference is equivalent to zero multiplicity.
Other values, including reuse tokens, do not retain the address. -/
theorem retainCount_eq_zero {values : List Value} {loc : Location} :
    values.countP (retainsLocation loc) = 0 ↔ .object (.heap loc) ∉ values := by
  have hit (v : Value) : retainsLocation loc v = true ↔ v = .object (.heap loc) := by
    cases v with
    | object ref => cases ref <;> simp [retainsLocation]
    | _ => simp [retainsLocation]
  simp [List.countP_eq_zero, hit]
  exact ⟨fun h mem => h _ mem rfl, fun h _ mem eq => h (eq ▸ mem)⟩

private theorem retain_effect {before after : RuntimeState} {v : Value}
    (ok : retainOwnedValue before v = .ok after) :
    after = {before with heap := after.heap} ∧
    ∀ l, findCell? after.heap l = (findCell? before.heap l).map
      fun c => added c (if retainsLocation l v then 1 else 0) := by
  cases v with
  | object ref =>
    cases ref with
    | tagged _ => cases ok; simp [retainsLocation, added_zero]
    | heap addr =>
      unfold retainOwnedValue incLocation getLiveCell at ok
      cases found : findCell? before.heap addr with
      | none => simp [found, Bind.bind, Except.bind] at ok
      | some c =>
        cases live : c.live with
        | false => simp [found, live, Bind.bind, Except.bind] at ok
        | true =>
          cases pers : c.persistent with
          | true =>
            simp [found, live, pers, Bind.bind, Except.bind, pure, Except.pure] at ok
            subst after
            refine ⟨rfl, fun l => ?_⟩
            by_cases same : addr = l
            · subst l; simp [found, added, pers]
            · simp [retainsLocation, same, added_zero]
          | false =>
            simp only [found, live, pers, ↓reduceIte, Bool.false_eq_true,
              Bind.bind, Except.bind] at ok
            obtain ⟨mid, write, hit, frame, _, next, globals, world, trace⟩ :=
              setCell_spec_of_find before addr c {c with rc := c.rc + 1} found
            simp only [live, pers] at write
            cases Except.ok.inj (write.symm.trans ok)
            refine ⟨?_, fun l => ?_⟩
            · rw [← next, ← globals, ← world, ← trace]
            by_cases same : addr = l
            · subst l; simp [retainsLocation, found, hit, added, pers]
            · rw [frame _ (Ne.symm same)]
              simp [retainsLocation, same, added_zero]
  | _ => cases ok; simp [retainsLocation, added_zero]

/-- Retaining a list changes only the heap. Each ordinary cell gains
exactly its multiplicity, persistent cells stay unchanged and absent
locations stay absent. No heap well-formedness assumption is needed. -/
theorem retainFold_effect {before after : RuntimeState} {values : List Value}
    (ok : values.foldlM retainOwnedValue before = .ok after) :
    after = {before with heap := after.heap} ∧
    ∀ l, findCell? after.heap l = (findCell? before.heap l).map fun c =>
      if c.persistent then c else { c with rc := c.rc + values.countP (retainsLocation l) } := by
  change _ ∧ ∀ l, findCell? after.heap l =
    (findCell? before.heap l).map fun c => added c (values.countP (retainsLocation l))
  induction values generalizing before with
  | nil =>
    cases ok
    simp [added_zero]
  | cons v vs ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at ok
    cases step : retainOwnedValue before v with
    | error => rw [step] at ok; cases ok
    | ok mid =>
      rw [step] at ok
      obtain ⟨first, cells⟩ := retain_effect step
      obtain ⟨last, rest⟩ := ih ok
      refine ⟨last.trans ?_, fun l => ?_⟩
      · rw [first]
      · rw [rest, cells, Option.map_map, List.countP_cons]
        simp only [Function.comp_def, added_add, Nat.add_comm (if retainsLocation l v then 1 else 0)]

private theorem retain_exists_iff {rt : RuntimeState} {v : Value} :
    (∃ after, retainOwnedValue rt v = .ok after) ↔
      ∀ l, v = .object (.heap l) → ∃ c, findCell? rt.heap l = some c ∧ c.live = true := by
  cases v with
  | object ref =>
    cases ref with
    | tagged _ => simp [retainOwnedValue]
    | heap l =>
      simp only [retainOwnedValue, incLocation, getLiveCell]
      cases found : findCell? rt.heap l with
      | none => simp [found, Bind.bind, Except.bind]
      | some c =>
        cases live : c.live with
        | false => simp [found, live, Bind.bind, Except.bind]
        | true =>
          obtain ⟨next, write, _⟩ :=
            setCell_spec_of_find rt l c {c with rc := c.rc + 1} found
          cases frozen : c.persistent with
          | true => simp [found, live, frozen, Bind.bind, Except.bind, pure, Except.pure]
          | false =>
            simp only [live, frozen] at write
            simp [found, live, frozen, write, Bind.bind, Except.bind]
  | _ => simp [retainOwnedValue]

/-- A retain scan succeeds exactly when every referenced heap location
is live at the start. Repeated references do not affect liveness. -/
theorem retainFold_iff {rt : RuntimeState} {values : List Value} :
    (∃ after, values.foldlM retainOwnedValue rt = .ok after) ↔
      ∀ l, Value.object (.heap l) ∈ values → ∃ c, findCell? rt.heap l = some c ∧ c.live = true := by
  induction values generalizing rt with
  | nil => simp [pure, Except.pure]
  | cons v vs ih =>
    have head := retain_exists_iff (rt := rt) (v := v)
    simp only [List.foldlM_cons, Bind.bind, Except.bind]
    cases step : retainOwnedValue rt v with
    | error e =>
      constructor
      · rintro ⟨_, impossible⟩
        cases impossible
      intro all
      obtain ⟨_, ok⟩ := head.mpr fun l eq => all l (List.mem_cons.mpr (.inl eq.symm))
      rw [step] at ok
      cases ok
    | ok mid =>
      have same (l) :
          (∃ c, findCell? mid.heap l = some c ∧ c.live = true) ↔
            ∃ c, findCell? rt.heap l = some c ∧ c.live = true := by
        rw [(retain_effect step).2]
        cases findCell? rt.heap l with
        | none => simp
        | some c => cases h : c.persistent <;> simp [added, h]
      rw [ih]
      constructor
      · intro tail l mem
        rcases List.mem_cons.mp mem with eq | later
        · exact head.mp ⟨_, step⟩ l eq.symm
        · exact (same l).mp (tail l later)
      · exact fun all l mem => (same l).mpr (all l (List.mem_cons_of_mem _ mem))

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
