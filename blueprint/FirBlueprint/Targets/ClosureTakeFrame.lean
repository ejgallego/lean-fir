import FirBlueprint.Targets.CallTakeInversion
import FirBlueprint.Targets.ClosureExactCount

open Lean Fir.LeanIR.Impure

namespace FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension

/-- A closure take changes only the heap. The selected parent determines
the ownership branch. In the shared case the parent loses a reference
before all ordinary cells, including the parent, gain their multiplicity. -/
theorem closureTake_effect {before after : RuntimeState} {location : Location}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (taken : takeClosureApplication before location = .ok (after, fn, arity, captures)) :
    after = {before with heap := after.heap} ∧
    ∃ parent, findCell? before.heap location = some parent ∧
      parent.live = true ∧ (parent.persistent = false → 0 < parent.rc) ∧
      ∀ l, findCell? after.heap l = (findCell? before.heap l).map fun c =>
        if parent.persistent then c
        else if parent.rc = 1 then
          if l = location then {c with rc := 0, live := false} else c
        else if c.persistent then c
        else {c with rc := (if l = location then c.rc - 1 else c.rc) +
          captures.toList.countP (retainsLocation l)} := by
  obtain ⟨parent, found, live, _, frozen | exclusive | shared⟩ := takeClosure_cases taken
  · obtain ⟨pers, rfl⟩ := frozen
    exact ⟨rfl, parent, found, live, by simp [pers], fun l => by simp [pers]⟩
  · obtain ⟨ordinary, one, write⟩ := exclusive
    obtain ⟨_, other, hit, frame, _, next, globals, world, trace⟩ :=
      setCell_spec_of_find before location parent {parent with rc := 0, live := false} found
    cases Except.ok.inj (other.symm.trans write)
    refine ⟨?_, parent, found, live, by intros; omega, fun l => ?_⟩
    · rw [← next, ← globals, ← world, ← trace]
    by_cases same : l = location
    · subst l; simp [ordinary, one, found, hit]
    · simp [frame l same, ordinary, one, same]
  · obtain ⟨ordinary, many, mid, write, fold⟩ := shared
    obtain ⟨_, other, hit, frame, _, next, globals, world, trace⟩ :=
      setCell_spec_of_find before location parent {parent with rc := parent.rc - 1} found
    cases Except.ok.inj (other.symm.trans write)
    rw [← Array.foldlM_toList] at fold
    obtain ⟨same, cells⟩ := retainFold_effect fold
    refine ⟨same.trans ?_, parent, found, live, by intros; omega, fun l => ?_⟩
    · rw [← next, ← globals, ← world, ← trace]
    have ne := Nat.ne_of_gt many
    rw [cells]
    by_cases self : l = location
    · subst l; simp [ordinary, ne, found, hit]
    · simp [frame l self, ordinary, ne, self]

/-- Consuming a closure application preserves `nextLocation` and every live
heap cell at locations other than the consumed closure, keeping its object,
liveness, and persistence intact while never decreasing its reference count. -/
theorem closureTake_frame
    {before after : RuntimeState} {location : Location}
    {fn : Name} {arity : Nat} {captures : Array Value}
    (taken : Fir.LeanIR.Impure.takeClosureApplication before location =
      .ok (after, fn, arity, captures)) :
    after.nextLocation = before.nextLocation ∧
    (∀ loc cell,
      loc ≠ location →
      findCell? before.heap loc = some cell →
      cell.live = true →
      ∃ cell',
        findCell? after.heap loc = some cell' ∧
        cell'.live = true ∧
        cell'.object = cell.object ∧
        cell'.persistent = cell.persistent ∧
        cell.rc ≤ cell'.rc) := by
  obtain ⟨rest, parent, _, _, _, cells⟩ := closureTake_effect taken
  have next := congrArg RuntimeState.nextLocation rest
  refine ⟨next, ?_⟩
  intro loc cell other start alive
  have effect := cells loc
  simp only [start, Option.map_some, ite_eq_right other] at effect
  refine ⟨_, effect, ?_⟩
  split
  · simp [alive]
  split
  · simp [alive]
  split <;> simp [alive]

end FirBlueprint.Targets.UnifiedFragment.ReuseClosureExtension
